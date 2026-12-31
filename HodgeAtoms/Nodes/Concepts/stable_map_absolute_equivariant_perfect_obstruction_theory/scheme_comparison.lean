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

/-- For a composite through a stack over a scheme, a lift on source atlases to a presentation with identity base atlas extends to a map of cotangent presentations. -/
theorem exists_presentationMap_to_scheme
    {X B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S))
    (I : RelativeDmCotangentPresentation g)
    (A : RelativeDmCotangentPresentation (g.vcomp h))
    (ha : A.base = schemeStackSmoothAtlas S)
    (l : I.source.U ⟶ A.source.U)
    (e : ofPresheafHom (yoneda.map l) ≫ A.source.map ≅ I.source.map) :
    Nonempty (RelativeDmCotangentPresentationMap (X := X) (S := schemeStack S)
      (X' := X) (S' := B) A I (𝟙 X.toSchPseudofunctor) h
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h))) := by
  rcases A with ⟨Abase, Asource, AchartMap, AchartComm, _⟩
  dsimp only at ha l e ⊢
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
  dsimp only at AchartMap AchartComm l e ⊢
  have hbase : ∃ k : I.base.U ⟶ S,
      Nonempty (ofPresheafHom (yoneda.map k) ≫
        Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor ≅
        I.base.map ≫ h) := by
    obtain ⟨k, ⟨iso⟩⟩ := exists_schemeStackMap_iso (I.base.map ≫ h)
    refine ⟨k, ⟨?_⟩⟩
    exact (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (ofPresheafHom (yoneda.map k))).trans iso.symm
  obtain ⟨k, ⟨hbaseComm⟩⟩ := hbase
  have hsourceComm : ofPresheafHom (yoneda.map l) ≫ Asource.map ≅
      I.source.map ≫ (𝟙 X.toSchPseudofunctor) :=
    e ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) I.source.map).symm
  have hcharts : l ≫ AchartMap = I.chartMap ≫ k := by
    let lm := ofPresheafHom (yoneda.map l)
    let pm := ofPresheafHom (yoneda.map AchartMap)
    let smic := ofPresheafHom (yoneda.map I.chartMap)
    let smk := ofPresheafHom (yoneda.map k)
    let h1 : (lm ≫ pm) ≅
        (lm ≫ pm) ≫ Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (lm ≫ pm)).symm
    let h2 : (lm ≫ pm) ≫ Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor ≅
        lm ≫ (Asource.map ≫ (g.vcomp h)) :=
      Bicategory.associator (B := SchPseudofunctor.{0}) lm pm
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) lm AchartComm
    let h3 : lm ≫ (Asource.map ≫ (g.vcomp h)) ≅
        (lm ≫ Asource.map) ≫ (g.vcomp h) :=
      (Bicategory.associator (B := SchPseudofunctor.{0}) lm Asource.map (g.vcomp h)).symm
    let h4 : (lm ≫ Asource.map) ≫ (g.vcomp h) ≅
        (I.source.map ≫ (𝟙 X.toSchPseudofunctor)) ≫ (g.vcomp h) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hsourceComm (g.vcomp h)
    let h5 : (I.source.map ≫ (𝟙 X.toSchPseudofunctor)) ≫ (g.vcomp h) ≅
        I.source.map ≫ (g.vcomp h) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) I.source.map) (g.vcomp h)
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
  refine Nonempty.intro ?_
  refine
    { sourceMap := l
      baseMap := k
      sourceComm := hsourceComm
      baseComm := hbaseComm
      chartsComm := hcharts
      coherent := ?_ }
  apply Iso.ext
  exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _

end HodgeAtoms.Stack
