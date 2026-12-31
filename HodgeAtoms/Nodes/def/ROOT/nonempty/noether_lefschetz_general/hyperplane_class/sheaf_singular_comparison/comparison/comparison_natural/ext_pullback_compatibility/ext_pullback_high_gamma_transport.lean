module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import Oka.Topology.Sheaves.Cohomology.Pullback
public import HodgeConjecture.Mathlib.Algebra.Homology.HomComplexPrecomp
public import HodgeConjecture.Mathlib.Algebra.Homology.Notation
public import TauCeti.Algebra.Homology.Adjunction
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeAtoms.SheafSingular

private lemma homComplexSingleIntegerIsoGlobalSections_hom_f_apply
    (Y : TopCat.{0}) (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℤ) (n : ℤ)
    (α : TopCat.Sheaf.const Y (AddCommGrpCat.of ℤ) ⟶ K.X n) :
    (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y K).hom.f n
        (CochainComplex.HomComplex.Cochain.fromSingleMk α (zero_add n)) =
      TopCat.Sheaf.integerConstantHomAddEquivGlobalSections (K.X n) α := by
  change TopCat.Sheaf.integerConstantHomAddEquivGlobalSections (K.X n)
      (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)
        (CochainComplex.HomComplex.Cochain.fromSingleMk α (zero_add n))) = _
  rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]

private lemma hadj_glob_aux {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    (M : TopCat.Sheaf AddCommGrpCat.{0} Z')
    (α : TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ) ⟶ M) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g
    let e := TopCat.Sheaf.pullbackConstantSheafIso g
    TopCat.Sheaf.integerConstantHomAddEquivGlobalSections (F.obj M)
        (e.inv.app (AddCommGrpCat.of ℤ) ≫ F.map α) =
      (adj.unit.app M).hom.app (.op (⊤ : Opens Z'))
        (TopCat.Sheaf.integerConstantHomAddEquivGlobalSections M α) := by
  intro F adj e
  let adjZ := constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop
  let adjY := constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop
  let adj1 := TopCat.Sheaf.pullbackConstantSheafAdj g
  let ΓZ := (sheafSections (Opens.grothendieckTopology Z') AddCommGrpCat.{0}).obj (Opposite.op ⊤)
  have hhomEq : adjY.homEquiv (AddCommGrpCat.of ℤ) (F.obj M)
        (e.inv.app (AddCommGrpCat.of ℤ) ≫ F.map α) =
      adjZ.homEquiv (AddCommGrpCat.of ℤ) M α ≫ ΓZ.map (adj.unit.app M) := by
    have h1 : adjY.homEquiv (AddCommGrpCat.of ℤ) (F.obj M)
          (e.inv.app (AddCommGrpCat.of ℤ) ≫ F.map α) =
        adj1.homEquiv (AddCommGrpCat.of ℤ) (F.obj M) (F.map α) := by
      rw [Adjunction.homEquiv_naturality_right,
        show e.inv.app (AddCommGrpCat.of ℤ) =
          (Adjunction.leftAdjointUniq adjY adj1).hom.app (AddCommGrpCat.of ℤ) from rfl,
        Adjunction.homEquiv_leftAdjointUniq_hom_app adjY adj1,
        Adjunction.homEquiv_unit]
    have h2 : adj1.homEquiv (AddCommGrpCat.of ℤ) (F.obj M) (F.map α) =
        adjZ.homEquiv (AddCommGrpCat.of ℤ)
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).obj (F.obj M))
          (adj.homEquiv (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) (F.obj M) (F.map α)) := rfl
    have h3 : adj.homEquiv (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) (F.obj M) (F.map α) =
        α ≫ adj.unit.app M := by
      rw [Adjunction.homEquiv_unit]
      exact (adj.unit.naturality α).symm
    rw [h1, h2, h3, Adjunction.homEquiv_naturality_right]
  have hpt := ConcreteCategory.congr_hom hhomEq (1 : ℤ)
  change (adjY.homEquiv (AddCommGrpCat.of ℤ) (F.obj M)
      (e.inv.app (AddCommGrpCat.of ℤ) ≫ F.map α)) (1 : ℤ) =
    (adj.unit.app M).hom.app (.op (⊤ : Opens Z'))
      ((adjZ.homEquiv (AddCommGrpCat.of ℤ) M α) (1 : ℤ)) at hpt
  dsimp only [TopCat.Sheaf.integerConstantHomAddEquivGlobalSections, AddEquiv.trans_apply,
    Adjunction.homAddEquiv_apply, AddCommGrpCat.homAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    ConcreteCategory.homEquiv, zmultiplesAddHom]
  exact hpt

private lemma ext_pullback_high_gamma_transport_gen {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] (k : ℤ)
    (SZ : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Z') ℤ) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let AZ := TopCat.Sheaf.integerConstantSingleComplex Z'
    let AY := TopCat.Sheaf.integerConstantSingleComplex Y'
    let e := TopCat.Sheaf.pullbackConstantSheafIso g
    let φA : AY ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ :=
      (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} Y') 0).map
        (e.inv.app (AddCommGrpCat.of ℤ)) ≫
        (F.mapCochainComplexSingleFunctor 0).inv.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let ΓunitMap : TopCat.Sheaf.globalSectionsComplexInt Z' SZ ⟶
        TopCat.Sheaf.globalSectionsComplexInt Y'
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) :=
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').mapHomologicalComplex
        ℤᵘᵖ).map
        (((Adjunction.mapHomologicalComplex (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
            g)
          (ComplexShape.up ℤ))).unit.app SZ)
    ∀ (zZ : CochainComplex.HomComplex.Cocycle AZ SZ k),
      (HomologicalComplex.homologyMapIso
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y'
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ)) k).hom
        (HomologicalComplex.homologyMap
          (CochainComplex.HomComplex.precompMap φA
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ)) k
          ((CochainComplex.HomComplex.homologyAddEquiv
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k).symm
            (CochainComplex.HomComplex.CohomologyClass.mk
              (CochainComplex.HomComplex.Cocycle.equivHomShift
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
                    (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
                  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso k).hom.app SZ))))) =
      HomologicalComplex.homologyMap ΓunitMap k
        ((HomologicalComplex.homologyMapIso
            (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ) k).hom
          ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
            (CochainComplex.HomComplex.CohomologyClass.mk zZ))) := by
  intro F AZ AY e φA ΓunitMap zZ
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g
  -- Cochain-level functoriality of `F` on `HomComplex AZ SZ`.
  let mapF : CochainComplex.HomComplex AZ SZ ⟶
      CochainComplex.HomComplex ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) :=
    { f := fun n => AddCommGrpCat.ofHom
        { toFun := fun z => z.map F
          map_zero' := CochainComplex.HomComplex.Cochain.map_zero AZ SZ n F
          map_add' := fun _ _ => CochainComplex.HomComplex.Cochain.map_add _ _ F }
      comm' := fun n m _ => by
        apply AddCommGrpCat.hom_ext
        ext z
        exact CochainComplex.HomComplex.δ_map n m z F }
  let mapFCocycle : CochainComplex.HomComplex.Cocycle AZ SZ k →+
      CochainComplex.HomComplex.Cocycle ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k :=
    { toFun := fun z =>
        CochainComplex.HomComplex.Cocycle.mk (z.1.map F) (k + 1) rfl (by
          rw [CochainComplex.HomComplex.δ_map,
            show CochainComplex.HomComplex.δ k (k + 1) z.1 = 0 from z.2,
            CochainComplex.HomComplex.Cochain.map_zero])
      map_zero' := by apply Subtype.ext; exact CochainComplex.HomComplex.Cochain.map_zero AZ SZ k F
      map_add' := fun _ _ => by apply Subtype.ext; exact CochainComplex.HomComplex.Cochain.map_add _ _ F }
  let mapFClass : CochainComplex.HomComplex.CohomologyClass AZ SZ k →+
      CochainComplex.HomComplex.CohomologyClass
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k :=
    CochainComplex.HomComplex.CohomologyClass.descAddMonoidHom
      ((CochainComplex.HomComplex.CohomologyClass.mkAddMonoidHom _ _ k).comp mapFCocycle) (by
        intro z hz
        obtain ⟨m, hm, a, ha⟩ := hz
        change CochainComplex.HomComplex.CohomologyClass.mk (mapFCocycle z) = 0
        rw [CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff]
        refine ⟨m, hm, a.map F, ?_⟩
        rw [CochainComplex.HomComplex.δ_map, ha]
        rfl)
  let mapFData : ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat ℤᵘᵖ k).map mapF)
      (CochainComplex.HomComplex.leftHomologyData AZ SZ k)
      (CochainComplex.HomComplex.leftHomologyData
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k) :=
    { φK := AddCommGrpCat.ofHom mapFCocycle
      φH := AddCommGrpCat.ofHom mapFClass
      commi := rfl
      commf' := by
        apply (cancel_mono (CochainComplex.HomComplex.leftHomologyData _ _ k).i).1
        rw [Category.assoc, show
          AddCommGrpCat.ofHom mapFCocycle ≫
            (CochainComplex.HomComplex.leftHomologyData _ _ k).i =
            (CochainComplex.HomComplex.leftHomologyData AZ SZ k).i ≫ mapF.f k from rfl,
          ← Category.assoc, ShortComplex.LeftHomologyData.f'_i,
          Category.assoc, ShortComplex.LeftHomologyData.f'_i]
        exact ((HomologicalComplex.shortComplexFunctor AddCommGrpCat ℤᵘᵖ k).map mapF).comm₁₂.symm
      commπ := rfl }
  -- Identify `mapFCocycle zZ` with the `equivHomShift` pullback cocycle.
  have hzF :
      CochainComplex.HomComplex.Cocycle.equivHomShift
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso k).hom.app SZ) =
        mapFCocycle zZ := by
    apply Subtype.ext
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    simp only [mapFCocycle, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      CochainComplex.HomComplex.Cocycle.mk_coe,
      CochainComplex.HomComplex.Cochain.map_v]
    simp [CochainComplex.HomComplex.Cocycle.equivHomShift_apply,
      CochainComplex.HomComplex.Cocycle.equivHomShift_symm_apply,
      CochainComplex.HomComplex.Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p),
      CochainComplex.HomComplex.Cochain.rightShift_v _ _ _ _ p p (add_zero p) q hpq]
    subst hpq
    simp
  -- Pullback of homology class along `mapF`.
  have hmapF_hom :
      (CochainComplex.HomComplex.homologyAddEquiv
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k).symm
        (CochainComplex.HomComplex.CohomologyClass.mk (mapFCocycle zZ)) =
      HomologicalComplex.homologyMap mapF k
        ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
          (CochainComplex.HomComplex.CohomologyClass.mk zZ)) := by
    apply (CochainComplex.HomComplex.homologyAddEquiv _ _ k).injective
    rw [AddEquiv.apply_symm_apply]
    have hcomm := ConcreteCategory.congr_hom mapFData.homologyMap_comm
      ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
        (CochainComplex.HomComplex.CohomologyClass.mk zZ))
    change CochainComplex.HomComplex.CohomologyClass.mk (mapFCocycle zZ) =
      (ConcreteCategory.hom
        (ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) k).map mapF) ≫
        (CochainComplex.HomComplex.leftHomologyData
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k).homologyIso.hom))
        ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
          (CochainComplex.HomComplex.CohomologyClass.mk zZ))
    rw [hcomm]
    change CochainComplex.HomComplex.CohomologyClass.mk (mapFCocycle zZ) =
      mapFClass (CochainComplex.HomComplex.homologyAddEquiv AZ SZ k
        ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
          (CochainComplex.HomComplex.CohomologyClass.mk zZ)))
    rw [AddEquiv.apply_symm_apply]
    rfl
  -- Adjunction transport on a single sheaf `M`.
  have hadj_glob := hadj_glob_aux g
  -- Cochain-complex-level square!
  have hsq : mapF ≫ CochainComplex.HomComplex.precompMap φA
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) ≫
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y'
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ)).hom =
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ).hom ≫ ΓunitMap := by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    obtain ⟨α, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
    have hRHS : ((TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ).hom ≫ ΓunitMap).f n
          (CochainComplex.HomComplex.Cochain.fromSingleMk α (zero_add n)) =
        (adj.unit.app (SZ.X n)).hom.app (.op (⊤ : Opens Z'))
          (TopCat.Sheaf.integerConstantHomAddEquivGlobalSections (SZ.X n) α) := by
      change (ΓunitMap.f n)
        ((TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ).hom.f n
          (CochainComplex.HomComplex.Cochain.fromSingleMk α (zero_add n))) = _
      rw [homComplexSingleIntegerIsoGlobalSections_hom_f_apply]
      have hΓ : ΓunitMap.f n =
          (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').map
            (adj.unit.app (SZ.X n)) := by
        change (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').map
            ((((Adjunction.mapHomologicalComplex adj) (ComplexShape.up ℤ)).unit.app SZ).f n) = _
        rw [Adjunction.mapHomologicalComplex_unit_app_f]
      rw [hΓ]
      rfl
    have hLHS_comp : CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)
          ((CochainComplex.HomComplex.Cochain.ofHom φA).comp
            ((CochainComplex.HomComplex.Cochain.fromSingleMk α (zero_add n)).map F) (zero_add n)) =
        e.inv.app (AddCommGrpCat.of ℤ) ≫ F.map α := by
      dsimp only [φA, AZ, AY, TopCat.Sheaf.integerConstantSingleComplex]
      rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_apply]
      simp only [CochainComplex.HomComplex.Cochain.comp_v _ _ (zero_add n) 0 0 n (add_zero 0) (zero_add n),
        CochainComplex.HomComplex.Cochain.ofHom_v, CochainComplex.HomComplex.Cochain.map_v,
        CochainComplex.HomComplex.Cochain.fromSingleMk_v]
      rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
        CategoryTheory.Functor.map_comp, Category.assoc]
      simp [CategoryTheory.Functor.mapCochainComplexSingleFunctor]
    have hLHS : (mapF ≫ CochainComplex.HomComplex.precompMap φA
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) ≫
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y'
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ)).hom).f n
          (CochainComplex.HomComplex.Cochain.fromSingleMk α (zero_add n)) =
        TopCat.Sheaf.integerConstantHomAddEquivGlobalSections (F.obj (SZ.X n))
          (e.inv.app (AddCommGrpCat.of ℤ) ≫ F.map α) := by
      let β : TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ) ⟶
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ).X n :=
        e.inv.app (AddCommGrpCat.of ℤ) ≫ F.map α
      have hpre : (CochainComplex.HomComplex.Cochain.ofHom φA).comp
            ((CochainComplex.HomComplex.Cochain.fromSingleMk α (zero_add n)).map F) (zero_add n) =
          CochainComplex.HomComplex.Cochain.fromSingleMk β (zero_add n) := by
        apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)).injective
        rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
        exact hLHS_comp
      change (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y'
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ)).hom.f n
          ((CochainComplex.HomComplex.Cochain.ofHom φA).comp
            ((CochainComplex.HomComplex.Cochain.fromSingleMk α (zero_add n)).map F)
            (zero_add n)) = _
      rw [hpre]
      exact homComplexSingleIntegerIsoGlobalSections_hom_f_apply Y'
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) n β
    exact hLHS.trans ((hadj_glob (SZ.X n) α).trans hRHS.symm)
  -- Apply `homologyMap · k` to `hsq`!
  rw [hzF, hmapF_hom]
  have hhom := congrArg (fun f => HomologicalComplex.homologyMap f k) hsq
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at hhom
  have hpt := ConcreteCategory.congr_hom hhom
    ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
      (CochainComplex.HomComplex.CohomologyClass.mk zZ))
  simpa [HomologicalComplex.homologyMapIso_hom] using hpt

/-- Transport of a cocycle through the inverse-image functor agrees, at the level
of the canonical Hom-complex-to-global-sections comparison, with the unit map on
global sections. -/
@[blueprint "ext_pullback_high_gamma_transport"]
theorem ext_pullback_high_gamma_transport {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] (k : ℤ) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let SZ := (singularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat
    let AZ := (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} Z') 0).obj
      (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let AY := (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} Y') 0).obj
      (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
    let e := TopCat.Sheaf.pullbackConstantSheafIso g
    let φA : AY ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ :=
      (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} Y') 0).map
        (e.inv.app (AddCommGrpCat.of ℤ)) ≫
        (F.mapCochainComplexSingleFunctor 0).inv.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let ΓunitMap : TopCat.Sheaf.globalSectionsComplexInt Z' SZ ⟶
        TopCat.Sheaf.globalSectionsComplexInt Y'
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) :=
      ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').mapHomologicalComplex
        ℤᵘᵖ).map
        (((Adjunction.mapHomologicalComplex (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
            g)
          (ComplexShape.up ℤ))).unit.app SZ)
    ∀ (zZ : CochainComplex.HomComplex.Cocycle AZ SZ k),
      (HomologicalComplex.homologyMapIso
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y'
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ)) k).hom
        (HomologicalComplex.homologyMap
          (CochainComplex.HomComplex.precompMap φA
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ)) k
          ((CochainComplex.HomComplex.homologyAddEquiv
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k).symm
            (CochainComplex.HomComplex.CohomologyClass.mk
              (CochainComplex.HomComplex.Cocycle.equivHomShift
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
                    (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
                  ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso k).hom.app SZ))))) =
      HomologicalComplex.homologyMap ΓunitMap k
        ((HomologicalComplex.homologyMapIso
            (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ) k).hom
          ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
            (CochainComplex.HomComplex.CohomologyClass.mk zZ))) :=
  ext_pullback_high_gamma_transport_gen g k
    ((singularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat)

end HodgeAtoms.SheafSingular
