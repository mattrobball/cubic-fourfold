module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.atlas_weight_sum
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The zero Cartesian bundle has zero carrier on the flat site. -/
theorem stackFiniteLocallyFree_zero_isZero_carrier (Q : StackInGroupoids.{0}) :
    IsZero (stackFiniteLocallyFree_zero Q).carrier := by
  let M := stackFiniteLocallyFree_zero Q
  have h : ∀ y, IsZero (M.pullback y).obj := stackFiniteLocallyFree_zero_pullback_obj_isZero
  have comparison {y z : Q.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ y) :
      M.carrier.val.obj (op z) ≃ Γ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj, ⊤) := by
    let i := (PresheafOfModules.evaluation _ (op (Over.mk f))).mapIso (M.pullbackIso y)
    exact ((CategoryTheory.forget _).mapIso i).toEquiv
  apply (IsZero.iff_id_eq_zero _).mpr
  ext y a
  let F := SheafOfModules.evaluation y.unop.base.ringCatSheaf (op ⊤)
  let : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have hsub := ModuleCat.subsingleton_of_isZero (F.map_isZero (h y.unop))
  let j := F.mapIso ((Scheme.Modules.pullbackId y.unop.base).app (M.pullback y.unop).obj)
  exact (comparison (𝟙 y.unop)).injective
    (((CategoryTheory.forget _).mapIso j).toEquiv.injective (@Subsingleton.elim _ hsub _ _))

/-- Descend a finite splitting through isomorphisms from its factors to the pullbacks
of the proposed quotient bundles, when the projected maps lift. -/
theorem exists_iso_of_atlas_factors {F Q : StackInGroupoids.{0}} (t : StackInGroupoids.Hom F Q)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (B : StackFiniteLocallyFreeModule Q)
    {ι : Type*} (l : List ι) (hl : l.Nodup) (K : ι → StackFiniteLocallyFreeModule Q)
    (E : ι → StackFiniteLocallyFreeModule F)
    (s : ∀ i, Retract (E i).carrier (stackFiniteLocallyFree_pullback t B).carrier)
    (ho : ∀ i j, i ≠ j → (s i).i ≫ (s j).r = 0)
    (hs : (l.map fun i => (s i).r ≫ (s i).i).sum = 𝟙 _)
    (κ : ∀ i, (E i).carrier ≅ (stackFiniteLocallyFree_pullback t (K i)).carrier)
    (lift : ∀ i, ∃ (u : B.carrier ⟶ (K i).carrier) (v : (K i).carrier ⟶ B.carrier),
      stackFiniteLocallyFree_pullbackMap t u = ((s i).r ≫ (s i).i) ≫ ((s i).r ≫ (κ i).hom) ∧
      stackFiniteLocallyFree_pullbackMap t v = ((κ i).inv ≫ (s i).i) ≫ ((s i).r ≫ (s i).i)) :
    Nonempty (B.carrier ≅ ((l.map K).foldr stackFiniteLocallyFree_biprod
      (stackFiniteLocallyFree_zero Q)).carrier) := by
  let M := stackFiniteLocallyFree_zero Q
  have hz := stackFiniteLocallyFree_zero_isZero_carrier Q
  let r (i : ι) : Retract (stackFiniteLocallyFree_pullback t (K i)).carrier
      (stackFiniteLocallyFree_pullback t B).carrier :=
    ⟨(κ i).inv ≫ (s i).i, (s i).r ≫ (κ i).hom, by simp⟩
  refine exists_iso_of_atlas_splitting t cover B M hz l hl K r ?_ ?_ ?_
  · intro i j hij
    simp only [r, Category.assoc, reassoc_of% (ho i j hij), zero_comp, comp_zero]
  · simpa only [r, Category.assoc, Iso.hom_inv_id_assoc] using hs
  · intro i
    obtain ⟨u, v, hu, hv⟩ := lift i
    exact ⟨u, v, by simpa [r] using hu, by simpa [r] using hv⟩

end HodgeAtoms.Stack
