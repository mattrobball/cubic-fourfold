module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_section_pair_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste

public section

namespace HodgeAtoms.Stack
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "classify(" X ", " U ", " P ", " s ")" =>
  ((sheafificationAdjunction J(X) (Type _)).homEquiv (yoneda.obj U) P).symm
    (yonedaEquiv.symm s)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison on sheafified representables pastes the two chart sections. -/
theorem etaleCompositionGeometricInverseImageIso_inv_sections
    {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (U : Site(Y)) (W : Site(Z))
    (s : ((sectionPairFunctor f hX hY).obj V).obj.obj (op U))
    (t : ((sectionPairFunctor g hY hZ).obj U).obj.obj (op W)) :
    let G := (inducedEtaleRingedToposMorphism g hY hZ).geometric
    let A := (presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj V)
    let a := classify(Y, U, (sectionPairFunctor f hX hY).obj V, s)
    let b := classify(Z, W, (sectionPairFunctor g hY hZ).obj U, t)
    let d := classify(Z, W, (sectionPairFunctor (g.vcomp f) hX hZ).obj V,
      etaleCompositeSectionPair f g hX hY hZ V U W s t)
    (b ≫ sectionPairsToEtaleInverseImage hY hZ g U) ≫
        G.L.map (a ≫ sectionPairsToEtaleInverseImage hX hY f V) ≫
        (etaleCompositionGeometricInverseImageIso f g hX hY hZ).inv.app A =
      d ≫ sectionPairsToEtaleInverseImage hX hZ (g.vcomp f) V := by
  intro G A a b d
  let P := sectionPairFunctor f hX hY
  let Q := sectionPairFunctor (g.vcomp f) hX hZ
  let R := sectionPairFunctor g hY hZ
  let c := etaleCompositionOnRepresentable f g hX hY hZ V
  let m := etaleComposeOnSectionPair f g hX hY hZ V U s
  have h₁ : G.L.map (sectionPairsToEtaleInverseImage hX hY f V) ≫
      (etaleCompositionGeometricInverseImageIso f g hX hY hZ).inv.app A =
      c ≫ sectionPairsToEtaleInverseImage hX hZ (g.vcomp f) V := by
    let β : P ⋙ G.L ≅ Q := NatIso.ofComponents
      (fun V => haveI := (etaleCompositionSectionPairLaws f g hX hY hZ).2 V
                asIso (etaleCompositionOnRepresentable f g hX hY hZ V))
      (fun a => (etaleCompositionSectionPairLaws f g hX hY hZ).1 a)
    let : G.L.IsLeftAdjoint := G.adj.isLeftAdjoint
    let e := (G.L.lanCompIsoOfPreserves uliftYoneda.{u + 1}).app P
    let δ := uliftYoneda.{u + 1}.lan.map β.hom
    let y : uliftYoneda.{u + 1}.obj V ⟶ A.obj :=
      (uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app V ≫
        (sheafificationAdjunction J(X) (Type (u + 1))).unit.app (yoneda.obj V)
    let uP := (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V
    let uQ := (uliftYoneda.{u + 1}.leftKanExtensionUnit Q).app V
    let uPG := (uliftYoneda.{u + 1}.leftKanExtensionUnit (P ⋙ G.L)).app V
    have ha : (etaleCompositionGeometricInverseImageIso f g hX hY hZ).inv.app A =
        e.hom.app A.obj ≫ δ.app A.obj := Category.id_comp _
    have he : G.L.map uP ≫ e.hom.app (uliftYoneda.{u + 1}.obj V) = uPG :=
      Functor.leftKanExtensionCompIsoOfPreserves_hom_fac_app G.L P uliftYoneda.{u + 1} V
    have hd : uPG ≫ δ.app (uliftYoneda.{u + 1}.obj V) = β.hom.app V ≫ uQ := by
      simp [uPG, δ, uQ, Functor.lan]
    rw [ha, sectionPairsToEtaleInverseImage_eq, sectionPairsToEtaleInverseImage_eq]
    dsimp only
    rw [← Functor.map_comp, ← Functor.map_comp]
    change G.L.map (uP ≫ (uliftYoneda.{u + 1}.leftKanExtension P).map y) ≫
      e.hom.app A.obj ≫ δ.app A.obj = c ≫ uQ ≫ (uliftYoneda.{u + 1}.leftKanExtension Q).map y
    have ne : G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map y) ≫ e.hom.app A.obj =
        e.hom.app (uliftYoneda.{u + 1}.obj V) ≫
          (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).map y := e.hom.naturality y
    have nd : (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).map y ≫ δ.app A.obj =
        δ.app (uliftYoneda.{u + 1}.obj V) ≫
          (uliftYoneda.{u + 1}.leftKanExtension Q).map y := δ.naturality y
    rw [Functor.map_comp, Category.assoc, ← Category.assoc _ (e.hom.app A.obj),
      ne, Category.assoc, nd, ← Category.assoc, he,
      ← Category.assoc, hd, Category.assoc]
    rfl
  have h₂ : sectionPairsToEtaleInverseImage hY hZ g U ≫ G.L.map a ≫ c = m := by
    let L := uliftYoneda.{u + 1}.leftKanExtension R
    let η := uliftYoneda.{u + 1}.leftKanExtensionUnit R
    let adj := Presheaf.restrictedULiftYonedaAdjunction.{u + 1} η
    have hc : (adj.homEquiv (P.obj V).obj (Q.obj V) c).app (op U) s = ULift.up m := by
      change (adj.homEquiv _ _ ((adj.homEquiv _ _).symm _)).app (op U) s = _
      erw [Equiv.apply_symm_apply]
      rfl
    have ht := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u + 1}
      (L := L) η (P := (P.obj V).obj) (Y := Q.obj V) c (Z := op U) s
    have hm : η.app U ≫ L.map (uliftYonedaEquiv.symm s) ≫ c = m :=
      congrArg ULift.down (ht.symm.trans hc)
    let adjY := sheafificationAdjunction J(Y) (Type (u + 1))
    have hunit : adjY.unit.app (yoneda.obj U) ≫ a.hom = yonedaEquiv.symm s :=
      (adjY.homEquiv_unit (yoneda.obj U) (P.obj V) a).symm.trans
        ((adjY.homEquiv (yoneda.obj U) (P.obj V)).apply_symm_apply (yonedaEquiv.symm s))
    rw [sectionPairsToEtaleInverseImage_eq]
    change (η.app U ≫ L.map ((uliftYonedaIsoYoneda.{u + 1, u + 1}).hom.app U) ≫
      L.map (adjY.unit.app (yoneda.obj U))) ≫ L.map a.hom ≫ c = _
    rw [Category.assoc, Category.assoc, ← Category.assoc _ (L.map a.hom),
      ← L.map_comp, hunit, ← Category.assoc _ (L.map (yonedaEquiv.symm s)), ← L.map_comp]
    exact hm
  have h₃ : b ≫ m = d := by
    let adjZ := sheafificationAdjunction J(Z) (Type (u + 1))
    apply (adjZ.homEquiv (yoneda.obj W) (Q.obj V)).injective
    rw [adjZ.homEquiv_naturality_right]
    dsimp only [b, d, adjZ]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (congrArg (m.hom.app (op W)) (yonedaEquiv.apply_symm_apply t))
  rw [G.L.map_comp, Category.assoc, Category.assoc, h₁,
    ← Category.assoc (G.L.map a), ← Category.assoc _ (G.L.map a ≫ c), h₂,
    ← Category.assoc, h₃]

end HodgeAtoms.Stack
