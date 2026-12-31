module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.TotalComplex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HodgeAtoms

attribute [local instance] siteCechTotalComplexShape

local notation "upNat" => ComplexShape.up ℕ
local notation "downNat" => ComplexShape.down ℕ

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- On a fixed diagonal, the finite coproduct of opposite summands identifies with the opposite
of the coproduct. Its composites with the summand inclusions and projections are the
Kronecker matrix. -/
@[blueprint "opposite_total_degreewise_iso"]
theorem oppositeTotalDegreewiseIso
    (K : HomologicalComplex₂ C upNat upNat) [K.HasTotal upNat] :
    let Kopp : HomologicalComplex₂ Cᵒᵖ downNat downNat :=
      ((HomologicalComplex.opFunctor C upNat).mapHomologicalComplex downNat).obj K.op
    ∀ n, ∃ e : (Kopp.total downNat).X n ≅ op ((K.total upNat).X n),
      (∀ p q (hpq : p + q = n),
        Kopp.ιTotal downNat p q n hpq ≫ e.hom ≫ (K.ιTotal upNat p q n hpq).op = 𝟙 _) ∧
      (∀ p q r s (hpq : p + q = n) (hrs : r + s = n), (p, q) ≠ (r, s) →
        Kopp.ιTotal downNat p q n hpq ≫ e.hom ≫ (K.ιTotal upNat r s n hrs).op = 0) := by
  intro Kopp n
  let F (a : {x : ℕ × ℕ // x.1 + x.2 = n}) := (K.X a.1.1).X a.1.2
  let G (a : {x : ℕ × ℕ // x.1 + x.2 = n}) := op (F a)
  have : Finite {x : ℕ × ℕ // x.1 + x.2 = n} :=
    inferInstanceAs (Finite ((fun i : ℕ × ℕ => i.1 + i.2) ⁻¹' {n}))
  let : HasBiproduct G := HasBiproduct.of_hasCoproduct G
  let e : ∐ G ≅ op (∐ F) :=
    (biproduct.isoCoproduct G).symm ≪≫ biproduct.isoProduct G ≪≫
      (opCoproductIsoProduct F).symm
  have he (a b : {x : ℕ × ℕ // x.1 + x.2 = n}) :
      Sigma.ι G a ≫ e.hom ≫ (Sigma.ι F b).op = biproduct.ι G a ≫ biproduct.π G b := by
    simp [e, G, Category.assoc, opCoproductIsoProduct_inv_comp_ι]
  refine ⟨e, ?_, ?_⟩
  · intro p q hpq
    change Sigma.ι G ⟨(p, q), hpq⟩ ≫ e.hom ≫ (Sigma.ι F ⟨(p, q), hpq⟩).op = 𝟙 _
    rw [he, biproduct.ι_π_self]
  · intro p q r s hpq hrs hne
    change Sigma.ι G ⟨(p, q), hpq⟩ ≫ e.hom ≫ (Sigma.ι F ⟨(r, s), hrs⟩).op = 0
    rw [he, biproduct.ι_π_ne]
    exact fun h => hne (congrArg Subtype.val h)

end HodgeAtoms
