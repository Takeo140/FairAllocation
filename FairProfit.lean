/-!
# FairProfit — profit that lasts is value created and shared

The most profitable code is not code that extracts the most from a
counterparty. Extraction is bounded by what the other side will
tolerate once. Value creation is bounded only by need, and it
compounds: a counterparty who gains comes back, and reinvested
surplus grows on itself. This file formalizes that claim in core
Lean 4, in the spirit of Adam Smith's market order and the Kyocera
Philosophy (altruism first): profit is legitimate and durable
exactly when the other side gains too.

No investment promise is made or implied. These are theorems about
an arithmetic model, not advice about any real asset.

## The model

A single exchange is three natural numbers:

* `cost`  — what producing the good or service costs the seller.
* `price` — what the buyer pays.
* `value` — what the good or service is worth to the buyer
  (need, in money units).

`sellerProfit = price - cost`, `buyerSurplus = value - price`, and
`createdValue = value - cost`: the total new value the exchange
brings into the world. An exchange is *sustainable* when
`cost ≤ price ≤ value`, so neither side loses.

Opportunities are scored by `needScore need scarcity = need *
scarcity`: need is the yardstick, scarcity the multiplier. Either
factor being zero makes the opportunity worthless, however large
the other is.

Compound growth reinvests surplus: `compound capital mult n =
capital * mult ^ n`, where `mult ≥ 1` is the per-period growth
multiplier in whole units (for example `mult = 2` is doubling;
finer rates are obtained by scaling the unit, as elsewhere in this
repository).

## What is machine-checked

* `split_invariant` — price only *splits* created value; it does
  not create it: `buyerSurplus + sellerProfit = createdValue`
  whenever the exchange is sustainable. Raising the price cannot
  raise the total. The only way to make more is to create more:
  lower `cost` or serve a higher `value` (a greater need).
* `both_gain` / `both_gain_strict` — a sustainable exchange leaves
  both sides nonnegative, and when there is room strictly inside
  the interval, a price exists at which both sides gain strictly.
  Win–win is not a slogan; it is an interval being nonempty.
* `extraction_breaks_sustainability` — a price above the buyer's
  value, or below the seller's cost, is not sustainable: one side
  is paying for the other's profit, and that trade does not repeat.
* `createdValue_mono_value`, `createdValue_antitone_cost` —
  serving greater need creates more value; producing more cheaply
  creates more value. These are the two honest levers of profit.
* `needScore_zero_left`, `needScore_zero_right`,
  `needScore_mono_left`, `needScore_mono_right` — need × scarcity
  is zero if either factor is zero, and monotone in each factor.
* `compound_ge_capital`, `compound_strict` — reinvested surplus
  never shrinks the capital when `mult ≥ 1`, and strictly grows it
  when `mult > 1`, the capital is positive, and at least one
  period passes.
* `compound_add` — periods compose: growing for `a + b` periods is
  growing for `a` and then for `b`. Compounding has no seams.
* `compound_mono_mult`, `compound_mono_capital` — a better
  multiplier or a larger starting capital never ends smaller.
* `repeated_fair_exchange` — repeating a sustainable exchange `n`
  times creates `n * createdValue` in total, split the same way
  each time. Durable profit is a fair exchange, repeated.
* `fair_price_exists` — the midpoint price is always sustainable
  when `cost ≤ value`: a fair split can always be named.

## Honest limits

Natural numbers only: values, costs, and prices are scaled to
integers before they enter the model, and the growth multiplier is
a whole number per period. The theorems say nothing about risk,
uncertainty, competition, information asymmetry, or whether any
real opportunity actually has the need and scarcity claimed for
it; measuring those is the entrepreneur's work, outside this
layer. "Most profitable" here means the structure that maximizes
created value over repetition, proved inside the model — not a
forecast about any market. This is a formal prototype in the
blueprint sense: a verified design others can build on.
-/

namespace FairProfit

/-- Seller's profit: price over cost. -/
def sellerProfit (cost price : Nat) : Nat := price - cost

/-- Buyer's surplus: value over price. -/
def buyerSurplus (price value : Nat) : Nat := value - price

/-- Total new value an exchange creates: value over cost. -/
def createdValue (cost value : Nat) : Nat := value - cost

/-- A sustainable exchange: neither side loses.
    `cost ≤ price ≤ value`. -/
def Sustainable (cost price value : Nat) : Prop :=
  cost ≤ price ∧ price ≤ value

/-- Price only splits created value; it does not create it.
    Raising the price moves value between the two sides and
    leaves the total exactly unchanged. -/
theorem split_invariant {cost price value : Nat}
    (h : Sustainable cost price value) :
    buyerSurplus price value + sellerProfit cost price
      = createdValue cost value := by
  obtain ⟨h1, h2⟩ := h
  unfold buyerSurplus sellerProfit createdValue
  omega

/-- In a sustainable exchange both sides gain at least nothing:
    profit and surplus are both real, nonnegative shares. -/
theorem both_gain {cost price value : Nat}
    (h : Sustainable cost price value) :
    sellerProfit cost price + buyerSurplus price value
      = createdValue cost value
    ∧ cost ≤ price ∧ price ≤ value := by
  constructor
  · have := split_invariant h
    omega
  · exact h

/-- When there is room strictly inside the interval, a price
    exists at which both sides gain strictly. Win–win is exactly
    the interval being nonempty. -/
theorem both_gain_strict {cost value : Nat} (h : cost + 1 < value) :
    ∃ price, Sustainable cost price value
      ∧ 0 < sellerProfit cost price
      ∧ 0 < buyerSurplus price value := by
  refine ⟨cost + 1, ⟨by omega, by omega⟩, ?_, ?_⟩
  · unfold sellerProfit; omega
  · unfold buyerSurplus; omega

/-- Extraction breaks sustainability: a price above the buyer's
    value makes the buyer pay for the seller's profit. -/
theorem extraction_breaks_sustainability {cost price value : Nat}
    (h : value < price) : ¬ Sustainable cost price value := by
  intro hs
  obtain ⟨h1, h2⟩ := hs
  omega

/-- Selling below cost breaks sustainability from the other side. -/
theorem below_cost_breaks_sustainability {cost price value : Nat}
    (h : price < cost) : ¬ Sustainable cost price value := by
  intro hs
  obtain ⟨h1, h2⟩ := hs
  omega

/-- Serving greater need creates more value. -/
theorem createdValue_mono_value {cost v₁ v₂ : Nat} (h : v₁ ≤ v₂) :
    createdValue cost v₁ ≤ createdValue cost v₂ := by
  unfold createdValue
  omega

/-- Producing more cheaply creates more value. -/
theorem createdValue_antitone_cost {c₁ c₂ value : Nat} (h : c₁ ≤ c₂) :
    createdValue c₂ value ≤ createdValue c₁ value := by
  unfold createdValue
  omega

/-- A fair split can always be named: the midpoint price is
    sustainable whenever the exchange creates nonnegative value. -/
theorem fair_price_exists {cost value : Nat} (h : cost ≤ value) :
    Sustainable cost ((cost + value) / 2) value := by
  unfold Sustainable
  omega

/-- Opportunity score: need × scarcity. Need is the yardstick,
    scarcity the multiplier. -/
def needScore (need scarcity : Nat) : Nat := need * scarcity

theorem needScore_zero_left (scarcity : Nat) :
    needScore 0 scarcity = 0 := by
  unfold needScore
  simp

theorem needScore_zero_right (need : Nat) :
    needScore need 0 = 0 := by
  unfold needScore
  simp

theorem needScore_mono_left {n₁ n₂ : Nat} (h : n₁ ≤ n₂) (scarcity : Nat) :
    needScore n₁ scarcity ≤ needScore n₂ scarcity := by
  unfold needScore
  exact Nat.mul_le_mul_right scarcity h

theorem needScore_mono_right {s₁ s₂ : Nat} (h : s₁ ≤ s₂) (need : Nat) :
    needScore need s₁ ≤ needScore need s₂ := by
  unfold needScore
  exact Nat.mul_le_mul_left need h

/-- Compound growth: reinvested surplus over `n` periods. -/
def compound (capital mult n : Nat) : Nat := capital * mult ^ n

/-- Reinvestment never shrinks capital when the multiplier is at
    least one. -/
theorem compound_ge_capital {capital mult n : Nat} (h : 1 ≤ mult) :
    capital ≤ compound capital mult n := by
  unfold compound
  have hpow : 1 ≤ mult ^ n := Nat.one_le_pow n mult h
  calc capital = capital * 1 := by simp
    _ ≤ capital * mult ^ n := Nat.mul_le_mul_left capital hpow

/-- With a multiplier above one, positive capital strictly grows
    over any positive number of periods. -/
theorem compound_strict {capital mult n : Nat}
    (hc : 0 < capital) (hm : 1 < mult) (hn : 0 < n) :
    capital < compound capital mult n := by
  unfold compound
  have hpow : 1 < mult ^ n := by
    calc 1 < mult := hm
      _ = mult ^ 1 := by simp
      _ ≤ mult ^ n := Nat.pow_le_pow_right (by omega) hn
  calc capital = capital * 1 := by simp
    _ < capital * mult ^ n :=
        Nat.mul_lt_mul_of_pos_left hpow hc

/-- Periods compose without seams: `a + b` periods of growth is
    `a` periods followed by `b` periods. -/
theorem compound_add (capital mult a b : Nat) :
    compound capital mult (a + b)
      = compound (compound capital mult a) mult b := by
  unfold compound
  rw [Nat.pow_add, Nat.mul_assoc]

/-- A better multiplier never ends smaller. -/
theorem compound_mono_mult {capital m₁ m₂ n : Nat} (h : m₁ ≤ m₂) :
    compound capital m₁ n ≤ compound capital m₂ n := by
  unfold compound
  exact Nat.mul_le_mul_left capital (Nat.pow_le_pow_left h n)

/-- A larger starting capital never ends smaller. -/
theorem compound_mono_capital {c₁ c₂ mult n : Nat} (h : c₁ ≤ c₂) :
    compound c₁ mult n ≤ compound c₂ mult n := by
  unfold compound
  exact Nat.mul_le_mul_right _ h

/-- Durable profit is a fair exchange, repeated: `n` repetitions
    of a sustainable exchange create `n * createdValue` in total,
    and the split between the sides is the same each time. -/
theorem repeated_fair_exchange {cost price value n : Nat}
    (h : Sustainable cost price value) :
    n * (buyerSurplus price value + sellerProfit cost price)
      = n * createdValue cost value := by
  rw [split_invariant h]

/-- Worked example: cost 60, price 80, value 100. The seller
    profits 20, the buyer gains 20, and 40 of new value exists
    that did not exist before the exchange. -/
example : Sustainable 60 80 100
    ∧ sellerProfit 60 80 = 20
    ∧ buyerSurplus 80 100 = 20
    ∧ createdValue 60 100 = 40 := by
  refine ⟨⟨by omega, by omega⟩, rfl, rfl, rfl⟩

/-- Worked example: doubling reinvested surplus for ten periods
    turns 1 into 1024. Compounding is repetition, not extraction. -/
example : compound 1 2 10 = 1024 := rfl

end FairProfit
