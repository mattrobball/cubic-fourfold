module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_derivation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.chosen_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry Limits Bicategory
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A tangent functional on the first chart extends over an étale refinement
of the product, keeping every function from the second ambient scheme fixed. -/
theorem regularSpecialization_productTangent
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (V W : RelativeConeEmbeddingChart p) [IsAffine V.U] [IsAffine W.P]
    {P Q T : Scheme.{0}} [IsAffine Q] (r : P ⟶ V.P) (s : P ⟶ W.P)
    (chart : StackInGroupoids.Hom (schemeStack P) (twoFibreProductStack V.toTarget W.toTarget))
    (het : IsRepresentableWith (HoldsViaSome @Etale) chart)
    (er : chart ≫ TauCeti.Stack.twoFiberProduct.fst V.toTarget W.toTarget ≅ schemeStackMap r)
    (es : chart ≫ TauCeti.Stack.twoFiberProduct.snd V.toTarget W.toTarget ≅ schemeStackMap s)
    (h : Q ⟶ P) [Etale h] (y : T ⟶ Q) (f : T ⟶ V.U) (hf : y ≫ h ≫ r = f ≫ V.i)
    (Ω : V.U.Modules) [Ω.IsQuasicoherent]
    (d : (@Scheme.Hom.conormal _ _ V.i (@IsImmersion.instOfIsClosedImmersion _ _ _ V.isClosedImmersion)).obj ⟶ Ω)
    (hd : IsChartCotangentDifferential hS a V Ω d)
    (t : Γ(Ω, ⊤) →ₛₗ[f.appTop.hom] Γ(T, ⊤)) :
    letI := V.isClosedImmersion
    ∃ D : Γ(Q, ⊤) →+ Γ(T, ⊤),
      (∀ u v, D (u * v) = y.appTop u * D v + y.appTop v * D u) ∧
      (∀ b, D ((h ≫ s).appTop b) = 0) ∧
      ∀ x : Γ(V.i.ker.sheaf, ⊤), D ((h ≫ r).appTop (V.i.ker.sheafι.app ⊤ x)) =
        t (Scheme.Modules.Hom.app d ⊤ (Scheme.Modules.Hom.app V.i.conormalObjIsoPullbackKer.inv ⊤
          (V.i.pullbackSections V.i.ker.sheaf ⊤ x))) := by
  have := V.isClosedImmersion
  obtain ⟨M, _, model, d₀, law, u, hu⟩ := isChartCotangentDifferential_exists_law hS a V Ω d hd
  let R := Γ(W.P, ⊤)
  let m : (schemeStack Q).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor := schemeStackMap h
  have he : IsRepresentableWith (HoldsViaSome @Etale) (m.vcomp chart) :=
    compositionRepresentable_of_comp (P₁ := @Etale) (P₂ := @Etale) (P₃ := @Etale)
      (fun k l hk hl => by have := hk; have := hl; infer_instance)
      m chart (schemeStackMap_representableEtale h) het
  obtain ⟨e, _, he'⟩ := IsSmoothChartConormalDifferential.chart_compatible (locP := _) law R W.P W.P.isoSpec W.toTarget W.smooth Q
    (m ≫ chart) he (h ≫ r) (h ≫ s)
    (α_ m chart _ ≪≫ whiskerLeftIso m er ≪≫ (coneSchemeMapComp h r).symm)
    (α_ m chart _ ≪≫ whiskerLeftIso m es ≪≫ (coneSchemeMapComp h s).symm)
  let _ : Q.Over (Spec R) := ⟨(h ≫ s) ≫ W.P.isoSpec.hom⟩
  let j := pullback.fst (h ≫ r) V.i
  let g := pullback.snd (h ≫ r) V.i
  let sq := IsPullback.of_hasPullback (h ≫ r) V.i
  let w := pullback.lift y f hf
  have hw : w ≫ j = y := pullback.lift_fst _ _ _
  have hw' : w ≫ g = f := pullback.lift_snd _ _ _
  let E : (Scheme.Modules.pullback g).obj Ω ≅ (Scheme.Modules.pullback j).obj (Q.relativeDifferentials R) :=
    (Scheme.Modules.pullback g).mapIso u ≪≫ (Scheme.Modules.pullbackComp g V.i).app M ≪≫
    (Scheme.Modules.pullbackCongr sq.w.symm).app M ≪≫ (Scheme.Modules.pullbackComp j (h ≫ r)).symm.app M ≪≫
    (Scheme.Modules.pullback j).mapIso e
  have hE : (Scheme.Modules.pullback g).map d ≫ E.hom =
      conormalCartesianMap sq ≫ (existsOrdinaryConormalDifferential (R := R) j).exists.choose := by
    unfold E
    simp only [Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, hu]
    exact IsSmoothChartConormalLaw.conormal_comp (locP := _) he'
  revert t
  rw [← hw']
  intro t
  let _ : Algebra R Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let _ : Algebra Γ(Q, ⊤) Γ(T, ⊤) := (w ≫ j).appTop.hom.toAlgebra
  let _ : Algebra R Γ(T, ⊤) :=
    ((w ≫ j).appTop.hom.comp ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom).toAlgebra
  obtain ⟨D, hD⟩ := regularSpecialization_chartDerivation R sq Ω d E hE w t
  refine ⟨D.toLinearMap.toAddMonoidHom, ?_, ?_, hD⟩
  · intro b c
    rw [← hw]
    exact D.leibniz b c
  · intro b
    have eq := D.map_algebraMap b
    change D (((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom b) = 0 at eq
    have hb : ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom b = (h ≫ s).appTop b := by
      rw [Scheme.baseRingToStructurePresheaf_app_top]
      exact (h ≫ s).baseRingToGlobalSections_eq_appTop b
    exact (congrArg D hb.symm).trans eq

end HodgeAtoms.Stack
