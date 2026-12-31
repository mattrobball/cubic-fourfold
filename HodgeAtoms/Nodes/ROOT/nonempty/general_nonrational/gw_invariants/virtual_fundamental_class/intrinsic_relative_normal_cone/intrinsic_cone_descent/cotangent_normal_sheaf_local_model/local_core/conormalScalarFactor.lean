module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.torsorTranslatedSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)


set_option backward.isDefEq.respectTransparency false in
include hG in
theorem conormalScalarFactor :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    ∀ (x : Z.toSchPseudofunctor.CoGrothendieck)
      (y : Z.toSchPseudofunctor.obj ⟨op x.base⟩) (s : Γ(x.base, ⊤))
      (u : (Q.obj x).fiber.E ⟶ (Q.obj ⟨x.base, y⟩).fiber.E),
      conormalScalarMap d x ⟨x.base, y⟩ (𝟙 x.base) s u →
      ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (p : x.base ⟶ z.base)
        (v : (Q.obj x).fiber.E ⟶ (Q.obj z).fiber.E),
        conormalScalarMap d x z p s v →
        ∃! f : (⟨x.base, y⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ z,
          f.base = p ∧ u ≫ normalQuotientCarrierMap (Q.map f) = v := by
  intro Q Z x y s u hu z p v hv
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  let A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X
  let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
  let Y : Z.toSchPseudofunctor.CoGrothendieck := ⟨x.base, y⟩
  haveI : Q.IsEquivalence := sliceExtensionTotalComparison_isEquivalence (quotientSlice A C)
  rw [conormalScalarMap_iff] at hu hv
  obtain ⟨⟨a, ha, hau⟩, hu⟩ := hu
  obtain ⟨⟨b, hb, hbv⟩, hv⟩ := hv
  have hbase (f : Y ⟶ z) : a ≫ (Q.map f).base = b ↔ f.base = p := by
    have hf : eqToHom Y.fiber.2.symm ≫ (Q.map f).base.left ≫ eqToHom z.fiber.2 =
        f.base := HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ f
    have h : eqToHom x.fiber.2.symm ≫ (a ≫ (Q.map f).base).left ≫ eqToHom z.fiber.2 =
        f.base := by
      calc
        _ = (eqToHom x.fiber.2.symm ≫ a.left ≫ eqToHom Y.fiber.2) ≫
            (eqToHom Y.fiber.2.symm ≫ (Q.map f).base.left ≫ eqToHom z.fiber.2) := by
              simp only [Over.comp_left, Category.assoc, eqToHom_trans_assoc,
                eqToHom_refl, Category.id_comp]
        _ = _ := by rw [ha, hf, Category.id_comp]
    constructor
    · intro e
      rw [e, hb] at h
      exact h.symm
    · intro e
      apply Over.OverMorphism.ext
      apply (cancel_epi (eqToHom x.fiber.2.symm)).mp
      apply (cancel_mono (eqToHom z.fiber.2)).mp
      rw [Category.assoc, Category.assoc, h, hb, e]
  have he : u ≫ (Q.obj Y).fiber.eps = v ≫ (Q.obj z).fiber.eps := by
    have e := (hu _ 1 (𝟙 _)).1.trans (hv _ 1 (𝟙 _)).1.symm
    simpa only [Category.id_comp] using e
  obtain ⟨m, hm, uniq⟩ := torsorTranslated_slice (Q.obj x) (Q.obj Y) (Q.obj z) a b
    (conormalScalarMap_over a x.fiber.2 Y.fiber.2 ha) u v hau hbv he (by
      intro W w w' hw
      obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := A) (Q.obj x).fiber.π w w' hw
      subst w'
      exact ⟨conormalScalePoint G W (((w ≫ (Q.obj x).fiber.π).left ≫ eqToHom x.fiber.2).appTop s) g,
        (hu W g w).2.symm, (hv W g w).2.symm⟩)
  refine ⟨Q.preimage m, ⟨(hbase _).mp ?_, ?_⟩, ?_⟩
  · rw [Q.map_preimage]
    exact hm.1
  · rw [Q.map_preimage]
    exact hm.2
  · intro f h
    apply Q.map_injective
    rw [Q.map_preimage]
    exact uniq (Q.map f) ⟨(hbase f).mpr h.1, h.2⟩

end HodgeAtoms.Stack.CotangentLocal
