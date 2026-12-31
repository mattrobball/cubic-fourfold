module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.Restriction
import TauCeti.Algebra.Homology.Embedding.Extend

public section

open CategoryTheory
open ComplexShape (embeddingUpNatAdd embeddingUpNat embeddingUpIntGE embeddingUpNatAdd_f)
open HomologicalComplex HomologicalComplex₂

namespace HodgeAtoms

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

local notation "Up" => ComplexShape.up ℕ

/-- At bidegree `(q,0)` of the retained bicomplex (inner cutoff `p`), the retained-to-full
inclusion sends the total summand to the `(q,p)` summand of the full total. -/
@[blueprint "retained_summand_ιTotal_type_form"]
theorem retainedSummand_ιTotal_type_form (K : HomologicalComplex₂ C Up Up) (p q : ℕ)
    [K.HasTotal Up] :
    let e := embeddingUpIntGE (p : ℤ)
    let eNat := embeddingUpNatAdd p
    let L : HomologicalComplex₂ C Up Up :=
      ((eNat.restrictionFunctor C).mapHomologicalComplex Up).obj K
    let _ : L.HasTotal Up := inferInstance
    let F := (L.total Up).extend e
    let A := (K.total Up).extend embeddingUpNat
    ∀ (i : F ⟶ A),
      (∀ b j n (h : ComplexShape.π Up Up Up (b, j) = n)
        (hn : embeddingUpNat.f (eNat.f n) = e.f n),
        ∃ h' : ComplexShape.π Up Up Up (b, eNat.f j) = eNat.f n,
          L.ιTotal Up b j n h ≫ (extendXIso (L.total Up) e (i := n) rfl).inv ≫
              i.f (e.f n) ≫ ((K.total Up).extendXIso embeddingUpNat hn).hom =
            K.ιTotal Up b (eNat.f j) (eNat.f n) h') →
      ∃ (hπ : ComplexShape.π Up Up Up (q, 0) = q)
        (hn : embeddingUpNat.f (eNat.f q) = e.f q)
        (h' : ComplexShape.π Up Up Up (q, eNat.f 0) = eNat.f q),
        L.ιTotal Up q 0 q hπ ≫ (extendXIso (L.total Up) e (i := q) rfl).inv ≫
            i.f (e.f q) ≫ ((K.total Up).extendXIso embeddingUpNat hn).hom =
          K.ιTotal Up q (eNat.f 0) (eNat.f q) h' := by
  intro e eNat L _ F A i hi
  have hπ : ComplexShape.π Up Up Up (q, 0) = q := Nat.add_zero q
  have hn : embeddingUpNat.f (eNat.f q) = e.f q := by
    rw [embeddingUpNatAdd_f]
    change (↑(q + p) : ℤ) = (p : ℤ) + q
    rw [Nat.cast_add, add_comm]
  obtain ⟨h', hcomp⟩ := hi q 0 q hπ hn
  exact ⟨hπ, hn, h', hcomp⟩

end HodgeAtoms
