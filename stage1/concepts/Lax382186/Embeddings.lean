import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Rat

/-!
---
title: Embeddings of semirings into rings, Q-algebras and fields
type: definition
---
An *embedding* of a commutative semiring $S$ into a semiring $T$ is an
injective semiring homomorphism $S \to T$. We say that $S$
- *embeds into a ring* if it has an embedding into a commutative ring,
- *embeds into a $\mathbb Q$-algebra* if it has an embedding into a
  commutative $\mathbb Q$-algebra, and
- *embeds into a field of characteristic $0$* if it has an embedding into
  such a field.

# Formalization notes

A semiring homomorphism `S →+* T` preserves $0$, $1$, $+$ and $\cdot$. A
commutative $\mathbb Q$-algebra is a commutative ring `A` together with a
ring homomorphism $\mathbb Q \to A$ (`Algebra ℚ A`). The target structures
range over types of the same universe as `S`.
-/

namespace Lax382186.Embeddings

variable (S : Type) [CommSemiring S]

/-- `S` embeds into a commutative ring. -/
def EmbedsIntoRing : Prop :=
  ∃ (R : Type) (_ : CommRing R) (f : S →+* R), Function.Injective f

/-- `S` embeds into a commutative `ℚ`-algebra. -/
def EmbedsIntoQAlgebra : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (f : S →+* A), Function.Injective f

/-- `S` embeds into a field of characteristic `0`. -/
def EmbedsIntoCharZeroField : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (f : S →+* K), Function.Injective f

end Lax382186.Embeddings
