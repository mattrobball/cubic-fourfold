module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_multiplier
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.chart_sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.quasicoherent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.unit
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_pulled_tests
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Transport a coordinate basis of ordinary relative differentials to the
corresponding sections on the small étale site. -/
theorem forgettingCartier_chart_basis {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (p : StackInGroupoids.Hom X (schemeStack S)) (hX : IsDeligneMumford X)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    {R : Type u} [CommRing R] [W.U.Over (Spec (CommRingCat.of R))]
    (j : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion j]
    (hj : (W.U ↘ Spec (CommRingCat.of R)) ≫ j = schemeChartToBase W p)
    (b : Γ(W.U, ⊤))
    (hb : Function.Bijective (fun r : Γ(W.U, ⊤) =>
      r • (W.U.universalDerivation R).d (X := op ⊤) b)) :
    let Ω := sheafDifferentialPair
      (inducedEtaleRingedToposMorphism p (schemeStack_isDeligneMumford S) hX).structureMap
    Function.Bijective (fun r : Γ(W.U, ⊤) =>
      dmChartFunction W r • Ω.2.d (dmChartFunction W b)) := by
  intro Ω
  obtain ⟨e, he, hd⟩ := dmDifferential_chart_sections p hX W j hj
  convert e.symm.bijective.comp hb using 1
  funext r
  apply e.injective
  simp only [Function.comp_apply, he, AddEquiv.apply_symm_apply]
  exact congrArg (fun z => r • z) (hd b)

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- For a contraction carrying a relative coordinate to a base multiple of
another one, compute injectivity and vanishing of the differential after
pulling to a marking, or to a further test of that marking. -/
theorem forgettingCartier_chart_bridge {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    (d : (dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
    (hd : DmRelativeDifferentialOnSections hX hY hX' hY' p p' g d)
    (Q : SchemeChartEtaleObjectData Y'.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (a : ((sectionPairFunctor g hY hY').obj W.object).obj.obj (op Q.object))
    (b : Γ(W.U, ⊤)) (x : Γ(Q.U, ⊤))
    (B : SchemeChartEtaleObjectData X'.toSchPseudofunctor)
    (t : ((sectionPairFunctor p' hX' hY').obj B.object).obj.obj (op Q.object))
    (c : Γ(B.U, ⊤))
    (hx : (relativeChartMap g hY' hY Q W a).appTop b =
      (relativeChartMap p' hY' hX' Q B t).appTop c * x)
    [IsAffine Q.U] [IsAffine W.U]
    (hb : Function.Bijective (fun r : Γ(W.U, ⊤) => dmChartFunction W r •
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d
        (dmChartFunction W b)))
    (hu : Function.Bijective (fun r : Γ(Q.U, ⊤) => dmChartFunction Q r •
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).2.d
        (dmChartFunction Q x)))
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z) (i : StackInGroupoids.Hom Z Y')
    (V : SchemeChartEtaleObjectData Z.toSchPseudofunctor) [IsAffine V.U]
    (s : ((sectionPairFunctor i hY' hZ).obj Q.object).obj.obj (op V.object)) :
    let k := (relativeChartMap i hZ hY' V Q s).appTop
      ((relativeChartMap p' hY' hX' Q B t).appTop c)
    let φ := ((dmModulePullback i hY' hZ).map d).val.app (op V.object)
    (Function.Injective φ ↔ Function.Injective (fun y => y * k)) ∧
      (φ = 0 ↔ k = 0) := by
  have hM := dmDifferentialPair_isQuasicoherent p hY hX
  have hN := dmDifferentialPair_isQuasicoherent p' hY' hX'
  have hP := modulePullback_isQuasicoherent g hY hY' _ hM
  have hgen := forgettingCartier_chart_pull_basis g hY hY' Q W a _ hM _ hb
  have h := forgettingCartier_chart_multiplier hX hY hX' hY' p p' g d hd Q W a b x B t c hx
  dsimp only at h
  rw [dmEvaluateDirectImage_unit_sectionPair] at h
  exact forgettingCartier_pulled_tests i hY' hZ V Q s hP hN d _ _ hgen hu _ h

end HodgeAtoms.Stack
