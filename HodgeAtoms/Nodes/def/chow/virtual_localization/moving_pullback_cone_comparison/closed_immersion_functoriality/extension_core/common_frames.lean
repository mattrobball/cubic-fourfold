module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.def.stack_layer.stack_points_map
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.normalized_input
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_pair
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_bases
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_shrink
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_shrink
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_shrink
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pairing_restriction
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.restrict_epi_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.id_restriction_map
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_pair
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_transport
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adapted_frames
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transport_frame_tangent
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open TauCeti.SheafOfModules (ringCatSheaf)


set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order

open scoped Classical

open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
/-- A simultaneous principal shrink of two framed charts promotes both
spanning families to generating equations, retaining their marked comparisons. -/

theorem coneSpecialization_commonFrames
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
      (κ'' : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E''.resolution.d (-1) 0) (by decide) ≅ E''.resolution)
    (N : StackFiniteLocallyFreeModule W.X) :
  let Q := stackFiniteLocallyFree_pullback w.left hE.M₁
  let U := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
  let _Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  ∀ (ν : StackConormalSurjection w.left N)
    (j : U.carrier ⟶ hE''.M₁.carrier) (p' : hE''.M₁.carrier ⟶ Q.carrier)
    (η₀ : StackPoints W.X),
    ConeSpecializationFramePair hW hM hB w p q E hE E'' hE'' κ κ'' N ν j p' η₀ →
    ConeSpecializationAdaptedFrames hW hM hB w p q E hE E'' hE'' κ κ'' N ν j p' η₀ := by
  intro Q U Pres ν j p' η₀ input
  refine input.out.elim fun A zz =>
    zz.elim fun au₀ zz =>
    zz.elim fun ap₀ zz =>
    zz.elim fun ip₀ zz =>
    zz.elim fun s zz =>
    zz.elim fun hs zz =>
    zz.elim fun hd zz =>
    zz.elim fun x zz =>
    zz.elim fun hx zz =>
    zz.elim fun Z zz =>
    zz.elim fun az zz =>
    zz.elim fun t zz =>
    zz.elim fun ht zz =>
    zz.elim fun jZ zz =>
    zz.elim fun hjZ zz =>
    zz.elim fun hcZ zz =>
    zz.elim fun ov zz =>
    zz.elim fun aZ zz =>
    zz.elim fun hk zz =>
    zz.elim fun hc zz =>
    zz.elim fun term zz =>
    zz.elim fun cart zz =>
    zz.elim fun sm zz =>
    zz.elim fun n zz =>
    zz.elim fun l zz =>
    zz.elim fun b₀ zz =>
    zz.elim fun b₁ zz =>
    zz.elim fun c₀ zz =>
    zz.elim fun a₁ zz =>
    zz.elim fun v zz =>
    zz.elim fun t₂ zz =>
    zz.elim fun v₂ zz =>
    zz.elim fun θ zz =>
    zz.elim fun hdim zz =>
    zz.elim fun su zz =>
    zz.elim fun sz zz =>
    zz.elim fun link zz =>
    zz.elim fun ev₂ zz =>
    zz.elim fun hν zz =>
    zz.elim fun hb₁ zz =>
    zz.elim fun hn₁ zz =>
    zz.elim fun hθ zz =>
    zz.elim fun frame zz =>
    zz.elim fun tan zz =>
    zz.elim fun frame₂ zz =>
    zz.elim fun tan₂ reps => ?_
  let V₂ : RelativeConeEmbeddingChart q.left := ⟨Z,t,ht,A.P,A.toTarget,A.smooth,jZ ≫ A.i,hcZ,ov⟩
  let ci := A.isClosedImmersion
  let C₀ : ClosedBaseChangeChart w.left := ⟨A.U,A.toSource,V₂.point,aZ,hc,term⟩
  let idx := (finSumFinEquiv (m := n) (n := l)).symm
  let α := fun i => A.i.ker.sheafι.app ⊤ (v i)
  let β := fun i => V₂.i.ker.sheafι.app ⊤ (t₂ (.inr i))
  let u := fun i => Scheme.Modules.Hom.app V₂.i.conormalObjIsoPullbackKer.inv ⊤
    (V₂.i.pullbackSections V₂.i.ker.sheaf ⊤ (t₂ i))
  let w₁ := fun i => Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.inv ⊤
    (A.i.pullbackSections A.i.ker.sheaf ⊤ (v i))
  let w₂ := fun i => Scheme.Modules.Hom.app V₂.i.conormalObjIsoPullbackKer.inv ⊤
    (V₂.i.pullbackSections V₂.i.ker.sheaf ⊤ (t₂ (idx i)))
  refine (coneSpecialization_shrinkPair (π := p) (q := q.left) (w := w.left) closed A s hs _ hd t ht jZ hcZ ov aZ hk term cart η₀ x hx w₁ u su sz v t₂ (fun _ => rfl) (fun _ => rfl)).elim fun D zz =>
    zz.elim fun a zz =>
    zz.elim fun x' zz =>
    zz.elim fun ex zz =>
    zz.elim fun ex' zz =>
    zz.elim fun au zz =>
    zz.elim fun ap zz =>
    zz.elim fun ip zz =>
    zz.elim fun oh zz =>
    zz.elim fun orr zz =>
    zz.elim fun pb zz =>
    zz.elim fun htg zz =>
    zz.elim fun dim zz =>
    zz.elim fun j' zz =>
    zz.elim fun cj zz =>
    zz.elim fun cji zz =>
    zz.elim fun s' zz =>
    zz.elim fun hs' zz =>
    zz.elim fun o zz =>
    zz.elim fun b₂ zz =>
    zz.elim fun k' zz =>
    zz.elim fun bh zz =>
    zz.elim fun br zz =>
    zz.elim fun es zz =>
    zz.elim fun pb' zz =>
    zz.elim fun pj zz =>
    zz.elim fun ek zz =>
    zz.elim fun km zz =>
    zz.elim fun tk zz =>
    zz.elim fun cart' zz =>
    zz.elim fun gen₁ zz =>
    zz.elim fun gen₂ zz =>
    zz.elim fun v' zz =>
    zz.elim fun t' zz =>
    zz.elim fun ev zz =>
    zz.elim fun et zz =>
    zz.elim fun fv ft => ?_
  let D' : RelativeConeEmbeddingChart q.left := ⟨Z,t,ht,D.P,s',hs',j' ≫ D.i,cji,o⟩
  have : IsAffine A.point.base := au₀
  have : IsAffine V₂.point.base := az
  have : IsAffine D.point.base := au
  have : IsAffine D'.point.base := az
  refine (coneSpecialization_shrinkBases w.left hE.M₁ U hE''.M₁ j p' (x := A.point) (y := V₂.point) aZ b₀ c₀ b₁ a₁ hb₁ hn₁ (x' := D.point) (y' := D'.point) a.pointMap b₂.pointMap k' km).elim fun B₀ zz =>
    zz.elim fun C zz =>
    zz.elim fun b' zz =>
    zz.elim fun a' zz =>
    zz.elim fun s₁ zz =>
    zz.elim fun hB₀ zz =>
    zz.elim fun hC zz =>
    zz.elim fun hb' zz =>
    zz.elim fun ha' zz =>
    zz.elim fun hb₁' zz =>
    zz.elim fun hc₁' zz =>
    zz.elim fun hl₁' zz =>
    zz.elim fun hr₁' hn₁' => ?_
  have ck : AlgebraicGeometry.IsClosedImmersion k'.base := ek.symm ▸ cj
  let C' : ClosedBaseChangeChart w.left := ⟨D.U,D.toSource,D'.point,k',ck,tk⟩
  have sm' := isRepresentableWith_smooth_of_etale D.etale
  have pull : IsPullback k'.base b₂.pointMap.base a.pointMap.base aZ.base := by rw [b₂.pointMap_base,a.pointMap_base,ek,hk]; exact pj
  refine (coneSpecialization_rightShrink ν C₀ C' sm sm' b₂.pointMap a.pointMap km.symm
    pull (fun i => c₀ i) (fun i => C i) (fun i => (hC i).trans (coneSpecialization_idRestrictionMap N b₂.pointMap (c₀ i))) θ v₂ hν hθ).elim fun θ' zz =>
    zz.elim fun v₂' zz => zz.elim fun ev₂' zz => zz.elim fun hν' hθ' => ?_
  let α' := fun i => a.r.appTop (α i)
  let β' := fun i => a.r.appTop (β i)
  have ee : (fun i => a.r.appTop (V₂.i.ker.sheafι.app ⊤ (t₂ i))) = Sum.elim α' β' := by
    funext i
    cases i with
    | inl i => exact congrArg a.r.appTop (link i)
    | inr i => rfl
  have front := congrArg (fun f : D.U ⟶ A.P => f.appTop) pb.w
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at front
  have cd := D.isClosedImmersion
  have : IsAffine V₂.U := az
  have : IsAffine V₂.P := ap₀
  have : IsAffine D'.U := az
  have : IsAffine D'.P := ap
  have : IsOpenImmersion b₂.h := by rw [bh]; infer_instance
  have : IsOpenImmersion b₂.r := by rw [br]; exact orr
  have : IsOpenImmersion a.h := oh
  have : IsOpenImmersion a.r := orr
  have : IsAffine D.U := au
  have : IsAffine A.U := au₀
  have : IsAffine A.P := ap₀
  have : AlgebraicGeometry.IsIntegral D.P := ip
  let w₁' := fun i => Scheme.Modules.Hom.app D.i.conormalObjIsoPullbackKer.inv ⊤
    (D.i.pullbackSections D.i.ker.sheaf ⊤ (v' i))
  let w₂' := fun i => Scheme.Modules.Hom.app (j' ≫ D.i).conormalObjIsoPullbackKer.inv ⊤
    ((j' ≫ D.i).pullbackSections (j' ≫ D.i).ker.sheaf ⊤ (t' (idx i)))
  have f₁ := coneSpecialization_transportFrameTangent hM hB p E hE (DerivedCategory.Q.mapIso κ)
    A n w₁ (fun i => b₀ i) frame D a pb w₁' (fun i => B₀ i) fv hB₀ tan
  have f₂ := coneSpecialization_transportFrameTangent hW hB q E'' hE'' (DerivedCategory.Q.mapIso κ'')
    V₂ (n+l) w₂ (fun i => a₁ (idx i)) frame₂ D' b₂ pb' w₂' (fun i => a' (idx i))
    (fun i => ft (idx i)) (fun i => ha' (idx i)) tan₂
  have transfer := coneSpecialization_frameTransport hM hB p E hE κ A D a pb (a.r ≫ s) htg dim
    hdim n α' b₀ B₀ hB₀ v v' ev fv
  have e₂ (i) : k'.base.ker.sheafι.app ⊤ (v₂' i) = D.i.appTop (β' i) := by
    refine (ev₂' i).trans ?_
    change a.pointMap.base.appTop (aZ.base.ker.sheafι.app ⊤ (v₂ i)) = _
    rw [a.pointMap_base, ev₂]
    exact (congrArg (fun g => (ConcreteCategory.hom g) (β i)) front).symm
  have g₂ : (j' ≫ D.i).ker.ideal ⟨⊤, isAffineOpen_top D.P⟩ =
      Ideal.span (Set.range (Sum.elim α' β')) := by
    rw [← ee]
    exact gen₂
  have et' (i) : D'.i.ker.sheafι.app ⊤ (t' i) = Sum.elim α' β' i :=
    (et i).trans (congrFun ee i)
  refine ⟨?_⟩
  refine ⟨D, au, ap, ip, a.r ≫ s, htg, dim, x', ex', Z, az, t, ht, j', cj, cji, s', hs', o, ?_⟩
  refine ⟨k', ek, ck, tk, cart', sm', n, l, α', β', B₀, b', C, a', v', t', v₂', θ', ?_⟩
  refine ⟨gen₁, g₂, ev, et', e₂, hν', hb₁', hn₁', hθ', ?_⟩
  refine ⟨f₁.1, f₁.2, f₂.1, f₂.2, ?_⟩
  refine ⟨?_⟩
  intro Pres₀ ww alg ha
  with_reducible_and_instances exact transfer reps.out ha

end HodgeAtoms
