module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

universe u

namespace HodgeAtoms

/-- The isomorphism over `U` from the normal cone of `i` to the pullback of the glued
associated-graded scheme along `i`, obtained from the canonical comparison
`normalConeAmbientComparison i`: it is the canonical identification of the normal cone
with the relative spectrum of the pulled-back Rees algebra
(`normalConeOverEqAmbientRelSpec`) followed by the inverse of the isomorphism from the
pullback to that relative spectrum built from the isomorphism supplied by
`normalConeAmbientComparison_spec`. Composing it with the first pullback projection
gives `normalConeAmbientComparison i` (`normalConeAmbientGluingIso_spec`), so the
gluing isomorphism is pinned by that specified comparison and its chart specification,
not by an arbitrary choice from `normalConeOverIsoAmbientGluing`. -/
noncomputable def normalConeAmbientGluingIso {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    (Over.mk i.normalConeToBase : Over U) ≅
      Over.mk (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase i) :=
  let j := i.liftCoborder
  let B := (GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra
  let D := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B).obj
  let G := Scheme.AffineZariskiSite.relativeGluingData
    (gradedStructureMap_coequifibered i.ker)
  let m : G.glued ≅ D.relativeSpec :=
    Classical.choose (normalConeAmbientComparison_spec i)
  let hm2 : m.hom ≫ D.relativeSpecToBase ≫ i = G.toBase :=
    (Classical.choose_spec (normalConeAmbientComparison_spec i)).2.1
  have hf : IsIso (pullback.fst G.toBase i) := by
    rw [← hm2, ← Category.assoc]
    apply pullback_snd_iso_of_left_factors_mono
  let se : pullback G.toBase i ≅ D.relativeSpec :=
    asIso (pullback.fst G.toBase i) ≪≫ m
  have hSe : se.hom ≫ D.relativeSpecToBase = pullback.snd G.toBase i := by
    apply (cancel_mono i).mp
    change ((pullback.fst G.toBase i ≫ m.hom) ≫ D.relativeSpecToBase) ≫ i = _
    rw [Category.assoc, Category.assoc, hm2, pullback.condition]
  eqToIso (normalConeOverEqAmbientRelSpec i) ≪≫ (Over.isoMk se hSe).symm

/-- Specification of `normalConeAmbientGluingIso i`: composing it with the first
pullback projection from the pullback of the glued associated-graded scheme along `i`
gives the canonical comparison `normalConeAmbientComparison i`, whose affine charts
are those specified in `normalConeAmbientComparison_spec`. -/
theorem normalConeAmbientGluingIso_spec {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] :
    (normalConeAmbientGluingIso i).hom.left ≫
      pullback.fst
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase i =
      normalConeAmbientComparison i := by
  have hm1 : normalConeAmbientComparison i ≫
        (Classical.choose (normalConeAmbientComparison_spec i)).hom =
      (eqToIso (normalConeOverEqAmbientRelSpec i)).hom.left :=
    (Classical.choose_spec (normalConeAmbientComparison_spec i)).1
  have key : (normalConeAmbientGluingIso i).hom.left ≫
        pullback.fst
          (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).toBase i =
      (eqToIso (normalConeOverEqAmbientRelSpec i)).hom.left ≫
        (Classical.choose (normalConeAmbientComparison_spec i)).inv := by
    simp [normalConeAmbientGluingIso, Category.assoc]
  rw [key]
  apply (cancel_mono
    (Classical.choose (normalConeAmbientComparison_spec i)).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact hm1.symm

end HodgeAtoms
