module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.flat_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.affine_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.qc_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat.base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
public section
open HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem restrictionBaseChange_of_semilinearEquiv
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{1}} {T : Sheaf K CommRingCat.{1}}
    (E : SheafOfModules.{1} (ringCatSheaf R)) (M : SheafOfModules.{1} (ringCatSheaf T))
    {B A : C} {V U : D} (g : B ⟶ A) (k : V ⟶ U)
    (s : R.obj.obj (op A) ≃+* T.obj.obj (op U))
    (t : R.obj.obj (op B) ≃+* T.obj.obj (op V))
    (i : E.val.obj (op A) ≃+ M.val.obj (op U))
    (j : E.val.obj (op B) ≃+ M.val.obj (op V))
    (h : ∀ a, t (R.obj.map g.op a) = T.obj.map k.op (s a))
    (hi : ∀ a x, i (a • x) = s a • i x)
    (hj : ∀ a x, j (a • x) = t a • j x)
    (hn : ∀ x, j (E.val.map g.op x) = M.val.map k.op (i x))
    (hM :
      let O := T.obj
      letI : Algebra (O.obj (op U)) (O.obj (op V)) := (O.map k.op).hom.toAlgebra
      letI : Module (O.obj (op U)) (M.val.obj (op V)) := Module.compHom _ (O.map k.op).hom
      ∀ [IsScalarTower (O.obj (op U)) (O.obj (op V)) (M.val.obj (op V))],
        IsBaseChange (O.obj (op V)) (show M.val.obj (op U) →ₗ[O.obj (op U)]
          M.val.obj (op V) from (M.val.map k.op).hom)) :
    let O := R.obj
    letI : Algebra (O.obj (op A)) (O.obj (op B)) := (O.map g.op).hom.toAlgebra
    letI : Module (O.obj (op A)) (E.val.obj (op B)) := Module.compHom _ (O.map g.op).hom
    ∀ [IsScalarTower (O.obj (op A)) (O.obj (op B)) (E.val.obj (op B))],
      IsBaseChange (O.obj (op B)) (show E.val.obj (op A) →ₗ[O.obj (op A)]
        E.val.obj (op B) from (E.val.map g.op).hom) := by
  intro O tower
  letI : Algebra (O.obj (op A)) (O.obj (op B)) := (O.map g.op).hom.toAlgebra
  letI : Module (O.obj (op A)) (E.val.obj (op B)) := Module.compHom _ (O.map g.op).hom
  letI : Algebra (T.obj.obj (op U)) (T.obj.obj (op V)) := (T.obj.map k.op).hom.toAlgebra
  letI : Module (T.obj.obj (op U)) (M.val.obj (op V)) := Module.compHom _ (T.obj.map k.op).hom
  haveI st : IsScalarTower (T.obj.obj (op U)) (T.obj.obj (op V)) (M.val.obj (op V)) :=
    ⟨fun _ _ _ => mul_smul _ _ _⟩
  exact IsBaseChange_of_semilinearEquiv _ _ (@hM st) s t i j h hi hj hn

structure IsCartesianOnAffine (P : SchPseudofunctor.{0})
    (E : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing P))) : Prop where
  baseChange : ∀ {Y Z : AlgebraicSpaceEtaleObject P}
      (g : Z ⟶ Y), IsAffineEtaleObject Y → IsAffineEtaleObject Z →
    let O := (structureSheafCommRing P).obj
    letI : Algebra (O.obj (op Y)) (O.obj (op Z)) := (O.map g.op).hom.toAlgebra
    letI : Module (O.obj (op Y)) (E.val.obj (op Z)) := Module.compHom _ (O.map g.op).hom
    ∀ [IsScalarTower (O.obj (op Y)) (O.obj (op Z)) (E.val.obj (op Z))],
      IsBaseChange (O.obj (op Z))
        (show E.val.obj (op Y) →ₗ[O.obj (op Y)] E.val.obj (op Z) from
          (E.val.map g.op).hom)

set_option backward.isDefEq.respectTransparency false in
theorem chartCartesian_of_comparison
    (U : SchPseudofunctor.{0})
    (E : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing U)))
    {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {T : Sheaf K CommRingCat.{1}}
    (M : SheafOfModules.{1} (ringCatSheaf T)) :
    let I := Σ Y : AlgebraicSpaceEtaleObject U,
      Σ A : Scheme.{0}, Y.V ≅ AlgSpace.ofScheme.obj A
    let O := (structureSheafCommRing U).obj
    let R := T.obj
    ∀ (B : I → D),
    (∃ (t : ∀ i : I, O.obj (op i.1) ≃+* R.obj (op (B i)))
      (u : ∀ i : I, E.val.obj (op i.1) ≃+ M.val.obj (op (B i))),
      (∀ i a x, u i (a • x) = t i a • u i x) ∧
      ∀ (i j : I) (g : i.1 ⟶ j.1),
        ∃ k : B i ⟶ B j, (∀ a, t i (O.map g.op a) = R.map k.op (t j a)) ∧
          ∀ x, u i (E.val.map g.op x) = M.val.map k.op (u j x)) →
    (∀ i j (k : B i ⟶ B j), IsAffine i.2.1 → IsAffine j.2.1 →
      letI : Algebra (R.obj (op (B j))) (R.obj (op (B i))) := (R.map k.op).hom.toAlgebra
      letI : Module (R.obj (op (B j))) (M.val.obj (op (B i))) := Module.compHom _ (R.map k.op).hom
      ∀ [IsScalarTower (R.obj (op (B j))) (R.obj (op (B i))) (M.val.obj (op (B i)))],
        IsBaseChange (R.obj (op (B i))) (show M.val.obj (op (B j)) →ₗ[R.obj (op (B j))]
          M.val.obj (op (B i)) from (M.val.map k.op).hom)) →
    IsCartesianOnAffine U E := by
  intro I O R B h hm
  obtain ⟨t, u, hs, hn⟩ := h
  constructor
  intro Y V g hY hV R' tower
  obtain ⟨Y₀, hY₀, ⟨eY⟩⟩ := (isAffineEtaleObject_iff Y).mp hY
  obtain ⟨V₀, hV₀, ⟨eV⟩⟩ := (isAffineEtaleObject_iff V).mp hV
  let j : I := ⟨Y, Y₀, eY⟩
  let i : I := ⟨V, V₀, eV⟩
  obtain ⟨k, hk, hk'⟩ := hn i j g
  refine restrictionBaseChange_of_semilinearEquiv E M g k (t j) (t i) (u j) (u i)
    hk (hs j) (hs i) hk' ?_
  intro _ st
  exact hm i j k hV₀ hY₀

section
set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

variable {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
  {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {T : Sheaf K CommRingCat.{1}}
  (v : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) T)
  (q : SchemeCharts(X.toSchPseudofunctor) ⥤ D)
  (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type 1) ⋙
      (Functor.whiskeringLeft _ _ _).obj (inducedFunctor _ :
        SchemeCharts(X.toSchPseudofunctor) ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor).op ≅
    sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)

set_option backward.isDefEq.respectTransparency false in
theorem chartCartesian_of_tests
    (r : Sheaf.ringedDirectImage v.geometric ⋙
        sheafToPresheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{1} ⋙
        (Functor.whiskeringLeft _ _ _).obj (inducedFunctor _ :
          SchemeCharts(X.toSchPseudofunctor) ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor).op ≅
      sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (hr : ∀ (A : SchemeCharts(X.toSchPseudofunctor))
        (x : ((Sheaf.ringedDirectImage v.geometric).obj T).obj.obj (op A.object)),
        ((r.hom.app T).app (op A)).hom x =
          (d.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T)).app (op A) x)
    (hβ : IsIso ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      v.geometric).homEquiv _ T v.structureMap))
    (W : SchemeCharts(X.toSchPseudofunctor))
    (dat : ChartSliceData (structureSheafCommRing X.toSchPseudofunctor) T v W.object (q.obj W)
      (geometricChartComparison (inducedFunctor _) q v.geometric d W))
    (M : SheafOfModules.{1} (ringCatSheaf (T.over (q.obj W)))) :
    ∀ (good : D → Prop), (∀ A : SchemeCharts(X.toSchPseudofunctor), IsAffine A.U → good (q.obj A)) →
    let Z := W.object
    let U := (ofAlgSpace Z.V).toSchPseudofunctor
    let I := Σ Y : AlgebraicSpaceEtaleObject U, Σ A : Scheme.{0}, Y.V ≅ AlgSpace.ofScheme.obj A
    let P := sliceChartFunctor hX Z
    let A : I → SchemeCharts(X.toSchPseudofunctor) := fun i =>
      ⟨(P.obj i.1).left, i.2.1, i.2.2⟩
    let f : ∀ i, A i ⟶ W := fun i => InducedCategory.homMk (P.obj i.1).hom
    let B := fun i => Over.mk (q.map (f i))
    let O := (structureSheafCommRing U).obj
    let R := (T.over (q.obj W)).obj
    let E := (normalChartSliceModules hX Z).obj ((Sheaf.moduleDirectImage dat.vA).obj M)
    (∀ (B C : Over (q.obj W)) (k : C ⟶ B), good B.left → good C.left →
      letI : Algebra (R.obj (op B)) (R.obj (op C)) := (R.map k.op).hom.toAlgebra
      letI : Module (R.obj (op B)) (M.val.obj (op C)) := Module.compHom _ (R.map k.op).hom
      ∀ [IsScalarTower (R.obj (op B)) (R.obj (op C)) (M.val.obj (op C))],
        IsBaseChange (R.obj (op C)) (show M.val.obj (op B) →ₗ[R.obj (op B)]
          M.val.obj (op C) from (M.val.map k.op).hom)) →
    IsCartesianOnAffine U E := by
  intro good hg Z U I P A f B O R E hm
  refine chartCartesian_of_comparison U E M B
    (exists_chartSlice_affineSections hX v q d r hr hβ W dat M) ?_
  intro i j k hi hj st
  exact hm (B j) (B i) k (hg (A j) hj) (hg (A i) hi)

end

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartCartesian_of_sliceData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let real := flatSlice_vectorModuleRealization F site q
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (r : Sheaf.ringedDirectImage v.geometric ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
        (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (_ : ∀ (Y : SchemeChartEtaleObjectData X)
        (x : ((Sheaf.ringedDirectImage v.geometric).obj O).obj.obj (op Y.object)),
        ((r.hom.app O).app (op Y)).hom x =
          (d.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj O)).app (op Y) x)
      (_ : IsIso ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        v.geometric).homEquiv _ O v.structureMap))
      (dat : ChartSliceData R O v Z.object q (geometricChartComparison A qb v.geometric d Z))
      (M : SheafOfModules.{1} (ringCatSheaf (O.over q)))
      (N' : QuasicoherentSheaf (AsSmall.down.obj q).base.left),
    M = real.choose_spec.choose.obj N' →
    IsCartesianOnAffine (ofAlgSpace Z.object.V).toSchPseudofunctor ((normalChartSliceModules hX Z.object).obj
      ((Sheaf.moduleDirectImage dat.vA).obj M)) := by
  intro X J R O K Z qb q A real v d r hr hβ dat M N' hM
  let good (Y : AsSmall.{1} F.CoGrothendieck) := IsAffine (AsSmall.down.obj Y).base.left
  refine chartCartesian_of_tests hX v qb d r hr hβ Z dat M good ?_ ?_
  · intro Y hY
    have he : (AsSmall.down.obj (qb.obj Y)).base.left = Y.U :=
      (schemeChartToBigFlat_base_map F).choose Y
    change IsAffine (AsSmall.down.obj (qb.obj Y)).base.left
    exact he.symm ▸ hY
  · rw [hM]
    intro B C k hB hC st
    exact flatSliceAffineBaseChange F site q N' B C k hB hC

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartEtaleAffineBaseChange {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let real := flatSlice_vectorModuleRealization F site q
    let v : Sheaf.RingedToposMorphism R O := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op :=
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    ∀ (dat : ChartSliceData R O v Z.object q (geometricChartComparison A qb v.geometric d Z)),
    let vU := dat.vA
    ∀ (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    ∀ E : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) ,
    E = toFlat ⋙ Sheaf.moduleDirectImage vU ⋙ normalChartSliceModules hX Z.object →
    ∀ N, IsChartAffineCartesian chart.U (E.obj N) := by
  intro X J R O K Z qb q A real v d dat vU sameScheme toFlat E hE N
  subst E
  let N' : QuasicoherentSheaf (AsSmall.down.obj q).base.left := sameScheme.symm ▸ N
  let M := real.choose_spec.choose.obj N'
  have hv := isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos
    F hF hStk site hX
  have hβ := chartComparison_beta_iso_of_canonical F hF hStk site hX v hv
  obtain ⟨r, hr⟩ := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose_spec
  have hh := chartCartesian_of_sliceData F hF hStk site hX chart v d r (hr.1.2 O) hβ dat
    (toFlat.obj N) N' (chartTransportModuleObj sameScheme real.choose_spec.choose N)
  have aux (H : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))
      (h : IsCartesianOnAffine (schemeStack chart.U).toSchPseudofunctor H) : IsChartAffineCartesian chart.U H :=
    ⟨h.baseChange⟩
  exact aux _ hh

end HodgeAtoms.Stack.CotangentLocal
