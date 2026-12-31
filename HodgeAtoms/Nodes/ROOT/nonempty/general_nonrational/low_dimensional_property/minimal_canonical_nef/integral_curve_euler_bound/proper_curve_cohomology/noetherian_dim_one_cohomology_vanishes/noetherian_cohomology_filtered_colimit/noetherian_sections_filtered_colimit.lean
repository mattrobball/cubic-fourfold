module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.Algebra.Category.Grp.AB

/-!
Sections of a filtered colimit of abelian sheaves on a Noetherian space are the colimit of the
sections.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopologicalSpace.Opens Opposite

universe u

/--
Let `T` be a Noetherian topological space, `F : J ⥤ Sheaf AddCommGrpCat T` a directed
(filtered) system of sheaves of abelian groups on `T`, and `c` a colimit cocone of `F` in the
category of abelian sheaves on `T` (so `c.pt = colim_a F_a`). Then for every open `U`, evaluating
at `U` (the legs `(c.ι.app a).val.app (op U) : F_a(U) ⟶ c.pt(U)`) still gives a colimit cocone
in abelian groups. Equivalently, the natural map `colim_a F_a(U) ⟶ c.pt(U)` (colimit taken in
`AddCommGrpCat`) is an isomorphism.
-/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.noetherian_sections_filtered_colimit"]
theorem noetherian_sections_filtered_colimit (T : TopCat.{u}) [NoetherianSpace T]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T)
    (c : Cocone F) (hc : IsColimit c) (U : Opens T) :
    Nonempty (IsColimit
      ((TopCat.Sheaf.forget AddCommGrpCat T ⋙
          (evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).obj (op U)).mapCocone c)) := by
  have hfinite_pairwise_test (T : TopCat.{u}) {J : Type u} [SmallCategory J]
      [IsFiltered J] [HasColimitsOfShape J (TopCat.Presheaf AddCommGrpCat.{u} T)]
      (F : J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T)
      {I : Type u} [Fintype I] (U : I → Opens T) :
      Nonempty (IsLimit
        ((colimit (F ⋙ TopCat.Sheaf.forget AddCommGrpCat T)).mapCone
          (Pairwise.cocone U).op)) := by
    classical
    let P : J ⥤ TopCat.Presheaf AddCommGrpCat.{u} T :=
      F ⋙ TopCat.Sheaf.forget AddCommGrpCat T
    let W : (Pairwise I)ᵒᵖ ⥤ (Opens T)ᵒᵖ := (Pairwise.diagram U).op
    let R : (Pairwise I)ᵒᵖ ⥤ J ⥤ AddCommGrpCat.{u} :=
      ((P ⋙ (Functor.whiskeringLeft (Pairwise I)ᵒᵖ (Opens T)ᵒᵖ AddCommGrpCat).obj W)).flip
    let d : Cone W := (Pairwise.cocone U).op
    let S : J ⥤ AddCommGrpCat.{u} :=
      P ⋙ (evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).obj d.pt
    let c : Cone R :=
      { pt := S
        π :=
          { app := fun k =>
              { app := fun j => (P.obj j).map (d.π.app k)
                naturality := by
                  intro j j' f
                  dsimp [S, P]
                  exact (P.map f).naturality (d.π.app k) |>.symm }
            naturality := by
              intro k k' f
              ext j x
              change ((P.obj j).map (d.π.app k')) x =
                (((P.obj j).map (d.π.app k) ≫ (P.obj j).map (W.map f)) x)
              rw [← Functor.map_comp, d.w f] } }
    have hc : IsLimit c := by
      apply evaluationJointlyReflectsLimits
      intro j
      change IsLimit ((P.obj j).mapCone d)
      have hp : (P.obj j).IsSheaf := (F.obj j).property
      exact ((TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections (P.obj j)).mp hp U).some
    let hc' : IsLimit (colim (J := J) (C := AddCommGrpCat.{u}).mapCone c) :=
      isLimitOfPreserves (colim (J := J) (C := AddCommGrpCat.{u})) hc
    exact ⟨by
      let Q : TopCat.Presheaf AddCommGrpCat.{u} T := colimit P
      let D₁ : (Pairwise I)ᵒᵖ ⥤ AddCommGrpCat.{u} := R ⋙ colim
      let D₂ : (Pairwise I)ᵒᵖ ⥤ AddCommGrpCat.{u} := W ⋙ Q
      let α : D₁ ≅ D₂ :=
        NatIso.ofComponents
          (fun k => (colimitObjIsoColimitCompEvaluation P (W.obj k)).symm)
          (by
            intro k k' f
            let e := colimitObjIsoColimitCompEvaluation P (W.obj k')
            apply (cancel_mono e.hom).1
            calc
              (D₁.map f ≫ (colimitObjIsoColimitCompEvaluation P (W.obj k')).inv) ≫ e.hom =
                  D₁.map f := by simp [Category.assoc, e]
              _ = (colimitObjIsoColimitCompEvaluation P (W.obj k)).inv ≫
                    (Q.map (W.map f) ≫ e.hom) := by
                  rw [colimit_map_colimitObjIsoColimitCompEvaluation_hom P (W.map f)]
                  simp
                  change
                    colimMap (P.whiskerLeft
                      ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).map (W.map f))) =
                      colimMap (P.whiskerLeft
                        ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).map (W.map f)))
                  rfl)
      let dQ : Cone D₂ := Q.mapCone d
      let c₀ : Cone D₁ := (colim (J := J) (C := AddCommGrpCat.{u})).mapCone c
      let e₀ : Q.obj d.pt ≅ colimit c.pt :=
        colimitObjIsoColimitCompEvaluation P d.pt
      let i : ((Cone.postcompose α.hom).obj c₀) ≅ dQ :=
        Cone.ext e₀.symm (by
          intro k
          let eₖ := colimitObjIsoColimitCompEvaluation P (W.obj k)
          dsimp [Cone.postcompose, c₀, dQ, α]
          apply (cancel_mono eₖ.hom).1
          change
            colimMap (P.whiskerLeft ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).map (d.π.app k))) ≫
                  eₖ.inv ≫ eₖ.hom =
              e₀.symm.hom ≫ Q.map (d.π.app k) ≫ eₖ.hom
          rw [colimit_map_colimitObjIsoColimitCompEvaluation_hom P (d.π.app k)]
          change
            colimMap (P.whiskerLeft ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).map (d.π.app k))) ≫
                  eₖ.inv ≫ eₖ.hom =
              e₀.symm.hom ≫ e₀.hom ≫
                colimMap (P.whiskerLeft ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).map (d.π.app k)))
          simp only [eₖ.inv_hom_id]
          change
            colimMap (P.whiskerLeft ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).map (d.π.app k))) =
              (e₀.inv ≫ e₀.hom) ≫
                colimMap (P.whiskerLeft ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).map (d.π.app k)))
          rw [e₀.inv_hom_id, Category.id_comp])
      exact IsLimit.ofIsoLimit
        ((IsLimit.postcomposeHomEquiv α c₀).symm hc') i
    ⟩

  have hfinite_unique_gluing_test (T : TopCat.{u})
      (P : TopCat.Presheaf AddCommGrpCat.{u} T) {I : Type u} (U : I → Opens T)
      (hlim : Nonempty (IsLimit (P.mapCone (Pairwise.cocone U).op)))
      (sf : ∀ i, ToType (P.obj (op (U i)))) (hcompat : P.IsCompatible U sf) :
      ∃! s : ToType (P.obj (op (iSup U))), P.IsGluing U sf s := by
    let PT : TopCat.Presheaf (Type u) T := P ⋙ forget AddCommGrpCat
    have hlimT : Nonempty (IsLimit (PT.mapCone (Pairwise.cocone U).op)) := by
      exact ⟨isLimitOfPreserves (forget AddCommGrpCat) hlim.some⟩
    have hu := (Types.isLimit_iff (PT.mapCone (Pairwise.cocone U).op)).mp hlimT
    have hcompatT : PT.IsCompatible U sf := by
      intro i j
      change (ConcreteCategory.hom (P.map (infLELeft (U i) (U j)).op)) (sf i) =
        (ConcreteCategory.hom (P.map (infLERight (U i) (U j)).op)) (sf j)
      exact hcompat i j
    obtain ⟨s, hs, huniq⟩ := hu (hcompatT.sectionPairwise)
      hcompatT.sectionPairwise.prop
    refine ⟨s, ?_, ?_⟩
    · have hglT : PT.IsGluing U sf s :=
        (TopCat.Presheaf.isGluing_iff_pairwise (F := PT) (U := U) (sf := sf)).2
          (by simpa [TopCat.Presheaf.IsCompatible.sectionPairwise] using hs)
      intro i
      change (ConcreteCategory.hom (P.map (Opens.leISup U i).op)) s = sf i
      exact hglT i
    · intro t ht
      have htT : PT.IsGluing U sf t := by
        intro i
        change (ConcreteCategory.hom (P.map (Opens.leISup U i).op)) t = sf i
        exact ht i
      exact huniq t (by
        simpa [TopCat.Presheaf.IsCompatible.sectionPairwise] using
          (TopCat.Presheaf.isGluing_iff_pairwise
            (F := PT) (U := U) (sf := sf) (s := t)).mp htT)

  have hfiltered_colimit_sheaf_test (T : TopCat.{u}) [NoetherianSpace T]
      {J : Type u} [SmallCategory J] [IsFiltered J]
      [HasColimitsOfShape J (TopCat.Presheaf AddCommGrpCat.{u} T)]
      (F : J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T) :
      (colimit (F ⋙ TopCat.Sheaf.forget AddCommGrpCat T)).IsSheaf := by
    let P : J ⥤ TopCat.Presheaf AddCommGrpCat.{u} T :=
      F ⋙ TopCat.Sheaf.forget AddCommGrpCat T
    let Q : TopCat.Presheaf AddCommGrpCat.{u} T := colimit P
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing Q).2
    intro I U sf hcompat
    have hcompact : IsCompact ((iSup U : Opens T) : Set T) :=
      (noetherianSpace_iff_opens T).mp ‹NoetherianSpace T› (iSup U)
    rcases hcompact.elim_finite_subcover (fun i => (U i : Set T))
        (fun i => (U i).2)
        (by rw [Opens.coe_iSup]) with ⟨s, hs⟩
    let Iₛ := { i : I // i ∈ s }
    let V : Iₛ → Opens T := fun j => U j.1
    have hV : iSup V = iSup U := by
      ext x
      constructor
      · intro hx
        rcases Opens.mem_iSup.mp hx with ⟨j, hj⟩
        exact Opens.mem_iSup.mpr ⟨j.1, hj⟩
      · intro hx
        rcases Opens.mem_iSup.mp hx with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp (hs (Opens.mem_iSup.mpr ⟨i, hi⟩)) with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hi with ⟨his, hxi⟩
        exact Opens.mem_iSup.mpr ⟨⟨i, his⟩, hxi⟩
    let sfV : ∀ j : Iₛ, ToType (Q.obj (op (V j))) := fun j => sf j.1
    have hcompatV : Q.IsCompatible V sfV := by
      intro j k
      exact hcompat j.1 k.1
    obtain ⟨g, hg, hgunique⟩ := hfinite_unique_gluing_test T Q V
      (hfinite_pairwise_test T F V) sfV hcompatV
    let gU : ToType (Q.obj (op (iSup U))) := Q.map (eqToHom hV.symm).op g
    have hgV : ∀ j : Iₛ, Q.map (Opens.leISup U j.1).op gU = sf j.1 := by
      intro j
      dsimp [gU]
      have hcomp : (eqToHom hV.symm).op ≫ (Opens.leISup U j.1).op =
          (Opens.leISup V j).op := by
        apply Subsingleton.elim
      rw [← ConcreteCategory.comp_apply, ← Q.map_comp, hcomp]
      exact hg j
    have hglU : Q.IsGluing U sf gU := by
      intro i
      let W : Iₛ → Opens T := fun j => V j ⊓ U i
      have hWi : iSup W = U i := by
        ext x
        constructor
        · intro hx
          rcases Opens.mem_iSup.mp hx with ⟨j, hxj⟩
          exact hxj.2
        · intro hx
          rcases Set.mem_iUnion.mp (hs (Opens.mem_iSup.mpr ⟨i, hx⟩)) with ⟨j, hj⟩
          rcases Set.mem_iUnion.mp hj with ⟨hjs, hxj⟩
          exact Opens.mem_iSup.mpr ⟨⟨j, hjs⟩, ⟨hxj, hx⟩⟩
      let sfW : ∀ j : Iₛ, ToType (Q.obj (op (W j))) := fun j =>
        Q.map (infLERight (V j) (U i)).op (sf i)
      have hcompatW : Q.IsCompatible W sfW := by
        intro j k
        dsimp [sfW]
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← Q.map_comp, ← Q.map_comp]
        have hmaps : (infLERight (V j) (U i)).op ≫ (infLELeft (W j) (W k)).op =
            (infLERight (V k) (U i)).op ≫ (infLERight (W j) (W k)).op := by
          apply Subsingleton.elim
        rw [hmaps]
      obtain ⟨w, hw, hwunique⟩ := hfinite_unique_gluing_test T Q W
        (hfinite_pairwise_test T F W) sfW hcompatW
      let gUi : ToType (Q.obj (op (U i))) := Q.map (Opens.leISup U i).op gU
      let gWi : ToType (Q.obj (op (iSup W))) := Q.map (eqToHom hWi).op gUi
      have hgWi : Q.IsGluing W sfW gWi := by
        intro j
        dsimp [gWi, gUi, sfW]
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← Q.map_comp, ← Q.map_comp]
        have hroute : (Opens.leISup U i).op ≫ (eqToHom hWi).op ≫
              (Opens.leISup W j).op =
            (Opens.leISup U j.1).op ≫ (infLELeft (V j) (U i)).op := by
          apply Subsingleton.elim
        rw [hroute, Q.map_comp, ConcreteCategory.comp_apply, hgV j, hcompat j i]
      let sWi : ToType (Q.obj (op (iSup W))) := Q.map (eqToHom hWi).op (sf i)
      have hsWi : Q.IsGluing W sfW sWi := by
        intro j
        dsimp [sWi, sfW]
        rw [← ConcreteCategory.comp_apply, ← Q.map_comp]
        have hroute : (eqToHom hWi).op ≫ (Opens.leISup W j).op =
            (infLERight (V j) (U i)).op := by
          apply Subsingleton.elim
        rw [hroute]
      have hsections : gWi = sWi := (hwunique gWi hgWi).trans (hwunique sWi hsWi).symm
      have hUi : gUi = sf i := by
        have hmap := congrArg (fun z => Q.map (eqToHom hWi.symm).op z) hsections
        simpa [gWi, sWi, ← ConcreteCategory.comp_apply, ← Q.map_comp] using hmap
      exact hUi
    refine ⟨gU, hglU, ?_⟩
    intro t ht
    let tV : ToType (Q.obj (op (iSup V))) := Q.map (eqToHom hV).op t
    have htV : Q.IsGluing V sfV tV := by
      intro j
      dsimp [tV, sfV]
      rw [← ConcreteCategory.comp_apply, ← Q.map_comp]
      have hroute : (eqToHom hV).op ≫ (Opens.leISup V j).op =
          (Opens.leISup U j.1).op := by
        apply Subsingleton.elim
      rw [hroute]
      exact ht j.1
    have httV : tV = g := hgunique tV htV
    have hgUmap : Q.map (eqToHom hV).op gU = g := by
      dsimp [gU]
      rw [← ConcreteCategory.comp_apply, ← Q.map_comp]
      have hroute : (eqToHom hV.symm).op ≫ (eqToHom hV).op = 𝟙 _ := by
        apply Subsingleton.elim
      rw [hroute]
      simp
    have hmap : Q.map (eqToHom hV).op t = Q.map (eqToHom hV).op gU :=
      httV.trans hgUmap.symm
    have hback := congrArg (fun z => Q.map (eqToHom hV.symm).op z) hmap
    rw [← ConcreteCategory.comp_apply, ← Q.map_comp] at hback
    have hroute : (eqToHom hV).op ≫ (eqToHom hV.symm).op = 𝟙 _ := by
      apply Subsingleton.elim
    rw [hroute] at hback
    simpa using hback

  have hpreserves_created_colimit (T : TopCat.{u})
      [HasColimitsOfShape J (TopCat.Presheaf AddCommGrpCat.{u} T)]
      (F : J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T)
      (hcreated : CreatesColimit F (TopCat.Sheaf.forget AddCommGrpCat T)) :
      PreservesColimit F (TopCat.Sheaf.forget AddCommGrpCat T) := by
    exact @preservesColimit_of_createsColimit_and_hasColimit
      (TopCat.Sheaf AddCommGrpCat.{u} T) inferInstance
      (TopCat.Presheaf AddCommGrpCat.{u} T) inferInstance
      J inferInstance F (TopCat.Sheaf.forget AddCommGrpCat T)
      hcreated inferInstance

  have htarget_core (T : TopCat.{u}) [NoetherianSpace T]
      [HasColimitsOfShape J (TopCat.Presheaf AddCommGrpCat.{u} T)]
      (F : J ⥤ TopCat.Sheaf AddCommGrpCat.{u} T)
      (c : Cocone F) (hc : IsColimit c) (U : Opens T) :
      Nonempty (IsColimit
        ((TopCat.Sheaf.forget AddCommGrpCat T ⋙
            (evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).obj (op U)).mapCocone c)) := by
    let P : J ⥤ TopCat.Presheaf AddCommGrpCat.{u} T :=
      F ⋙ TopCat.Sheaf.forget AddCommGrpCat T
    have hcanon : (colimit P).IsSheaf := hfiltered_colimit_sheaf_test T F
    have hcreates : CreatesColimit F (TopCat.Sheaf.forget AddCommGrpCat T) :=
      CategoryTheory.Sheaf.createsColimitOfIsSheaf F (by
        intro c' hc'
        let e : c'.pt ≅ colimit P :=
          hc'.coconePointUniqueUpToIso (colimit.isColimit P)
        exact (TopCat.Presheaf.isSheaf_iso_iff e).mpr hcanon)
    have hp : PreservesColimit F (TopCat.Sheaf.forget AddCommGrpCat T) :=
      hpreserves_created_colimit T F hcreates
    have hforget : IsColimit ((TopCat.Sheaf.forget AddCommGrpCat T).mapCocone c) :=
      (hp.preserves hc).some
    exact ⟨isColimitOfPreserves
      ((evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) hforget⟩

  let hshape : HasColimitsOfShape J (TopCat.Presheaf AddCommGrpCat.{u} T) :=
    (inferInstance : HasColimitsOfShape J ((Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}))
  exact @htarget_core T ‹NoetherianSpace T› hshape F c hc U
