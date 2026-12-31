module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A prescribed pair of atlas lifts defines a comparison over the identity scheme atlas. -/
theorem bigJFixed_ground_map
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {p : StackInGroupoids.Hom X (schemeStack S)} {g : StackInGroupoids.Hom Y B}
    {τ : StackInGroupoids.Hom Y X} {h : StackInGroupoids.Hom B (schemeStack S)}
    {I : RelativeDmCotangentPresentation g} {A : RelativeDmCotangentPresentation p}
    (w : (τ ≫ p : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ g ≫ h)
    (ha : A.base = schemeStackSmoothAtlas S)
    (l : I.source.U ⟶ A.source.U)
    (hsourceComm : ofPresheafHom (yoneda.map l) ≫ A.source.map ≅ I.source.map ≫ τ)
    (k : I.base.U ⟶ A.base.U)
    (hbaseComm : ofPresheafHom (yoneda.map k) ≫ A.base.map ≅ I.base.map ≫ h) :
    ∃ P : RelativeDmCotangentPresentationMap A I τ h w,
      P.baseMap = k ∧ P.sourceMap = l ∧ HEq P.sourceComm hsourceComm := by
  rcases A with ⟨Abase, Asource, AchartMap, AchartComm, _⟩
  dsimp only at ha l hsourceComm k hbaseComm ⊢
  obtain ⟨A0, hA0U, hA0map, hA0eq⟩ := schemeStackSmoothAtlas_spec S
  have hAeq : Abase = A0 := ha.trans hA0eq.symm
  clear ha hA0eq
  subst Abase
  rcases A0 with ⟨AU, Amap, Asm, Asu⟩
  dsimp only at hA0U hA0map
  subst AU
  have hAmap : Amap = Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor :=
    eq_of_heq hA0map
  subst Amap
  dsimp only at AchartMap AchartComm l hsourceComm k hbaseComm ⊢
  have hcharts : l ≫ AchartMap = I.chartMap ≫ k := by
    let lm := ofPresheafHom (yoneda.map l)
    let pm := ofPresheafHom (yoneda.map AchartMap)
    let smic := ofPresheafHom (yoneda.map I.chartMap)
    let smk := ofPresheafHom (yoneda.map k)
    let h1 : (lm ≫ pm) ≅
        (lm ≫ pm) ≫ Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (lm ≫ pm)).symm
    let h2 : (lm ≫ pm) ≫ Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor ≅
        lm ≫ (Asource.map ≫ p) :=
      Bicategory.associator (B := SchPseudofunctor.{0}) lm pm
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) lm AchartComm
    let h3 : lm ≫ (Asource.map ≫ p) ≅
        (lm ≫ Asource.map) ≫ p :=
      (Bicategory.associator (B := SchPseudofunctor.{0}) lm Asource.map p).symm
    let h4 : (lm ≫ Asource.map) ≫ p ≅
        (I.source.map ≫ τ) ≫ p :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hsourceComm p
    let h5 := Bicategory.associator (B := SchPseudofunctor.{0}) I.source.map τ p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) I.source.map w
    let h6 :=
      (Bicategory.associator (B := SchPseudofunctor.{0}) I.source.map g h).symm
    let h7 : (I.source.map ≫ g) ≫ h ≅ (smic ≫ I.base.map) ≫ h :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) I.chartComm.symm h
    let h8 : (smic ≫ I.base.map) ≫ h ≅ smic ≫ (I.base.map ≫ h) :=
      Bicategory.associator (B := SchPseudofunctor.{0}) smic I.base.map h
    let h9 : smic ≫ (I.base.map ≫ h) ≅
        smic ≫ (smk ≫ Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) smic hbaseComm.symm
    let h10 : smic ≫ (smk ≫ Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) ≅
        (smic ≫ smk) ≫ Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor :=
      (Bicategory.associator (B := SchPseudofunctor.{0}) smic smk
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)).symm
    let h11 : (smic ≫ smk) ≫ Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor ≅
        smic ≫ smk :=
      Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (smic ≫ smk)
    let niso : (lm ≫ pm) ≅ (smic ≫ smk) :=
      h1 ≪≫ h2 ≪≫ h3 ≪≫ h4 ≪≫ h5 ≪≫ h6 ≪≫ h7 ≪≫ h8 ≪≫ h9 ≪≫ h10 ≪≫ h11
    let e :
        (show (schemeStack I.source.U).toSchPseudofunctor ⟶
            (schemeStack S).toSchPseudofunctor from
          HodgeAtoms.schemeStackMap (l ≫ AchartMap)) ≅
        (show (schemeStack I.source.U).toSchPseudofunctor ⟶
            (schemeStack S).toSchPseudofunctor from
          HodgeAtoms.schemeStackMap (I.chartMap ≫ k)) := by
      rw [HodgeAtoms.Stack.schemeStackMap_comp_eq l AchartMap,
          HodgeAtoms.Stack.schemeStackMap_comp_eq I.chartMap k]
      exact niso
    have h := e.hom.as.app ⟨Opposite.op I.source.U⟩ |>.toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 I.source.U)))
    rw [HodgeAtoms.schemeStackMap_def, HodgeAtoms.schemeStackMap_def] at h
    have h' : (𝟙 I.source.U ≫ (l ≫ AchartMap) :
        I.source.U ⟶ S) =
        𝟙 I.source.U ≫ (I.chartMap ≫ k) := Discrete.eq_of_hom h
    simpa using h'
  refine ⟨⟨l,k,hsourceComm,hbaseComm,hcharts,?_⟩, rfl, rfl, HEq.rfl⟩
  apply Iso.ext
  exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _

end HodgeAtoms.Stack
