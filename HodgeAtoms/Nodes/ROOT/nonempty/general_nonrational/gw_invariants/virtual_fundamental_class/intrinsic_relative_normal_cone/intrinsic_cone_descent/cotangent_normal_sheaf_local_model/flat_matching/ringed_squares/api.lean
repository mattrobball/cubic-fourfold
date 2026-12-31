module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.adjoint_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cone_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ambient_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_value.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

open DerivedCategory (Q homologyFunctorFactors singleFunctorCompHomologyFunctorIso)
open HomologicalComplex
/-- A change of coefficients and the inverse change on the chosen class
preserve the normalization of the projection. -/
theorem projection_retraction_single {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M N : E} {L : CochainComplex E ℤ} (i : N ≅ M)
    (k : N ⟶ L.homology (-1)) (b : Q.obj L ⟶ (DerivedCategory.singleFunctor E (-1)).obj N)
    (hk : k ≫ (homologyFunctorFactors E (-1)).inv.app L ≫
      (DerivedCategory.homologyFunctor E (-1)).map b ≫
      (singleFunctorCompHomologyFunctorIso E (-1)).hom.app N = 𝟙 N) :
    (i.inv ≫ k) ≫ (homologyFunctorFactors E (-1)).inv.app L ≫
      (DerivedCategory.homologyFunctor E (-1)).map
        (b ≫ (DerivedCategory.singleFunctor E (-1)).map i.hom) ≫
      (singleFunctorCompHomologyFunctorIso E (-1)).hom.app M = 𝟙 M := by
  let H := DerivedCategory.homologyFunctor E (-1)
  let σ := (singleFunctorCompHomologyFunctorIso E (-1)).hom
  have h : H.map ((DerivedCategory.singleFunctor E (-1)).map i.hom) ≫ σ.app M =
      σ.app N ≫ i.hom := σ.naturality i.hom
  rw [Functor.map_comp, Category.assoc, Category.assoc, h, reassoc_of% hk,
    i.inv_hom_id]

open PresheafCotangent
/-- On the normalized ideal generators the component of the roof,
followed by projection, gives the transported relation class. -/
theorem conormalGenerator_transport {A B C : Sheaf J CommRingCat.{w}}
    (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]
    {M N : SheafOfModules.{w} (ringCatSheaf C)}
    (kM : cotangentKernelInQuotientRing.{w} β ≅ M) :
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map β ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf C)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  let ηβ := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 D) ψ).unit.app
    (cotangentKernelInSourceRing.{w} β)
  let adj : F ⊣ Sheaf.moduleDirectImage g :=
    Sheaf.modulePullbackDirectImageAdjunction B C g
  let Lα := cotangentCochainComplexOfSheafMap.{w} α
  let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
  let toUnderlying := eqToIso ((Sheaf.moduleDirectImage_comp_underlying g))
  let ηF : Lα.X 0 ⟶ (Sheaf.moduleDirectImage g).obj (X.X 0) := adj.unit.app (Lα.X 0)
  let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  let ξ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)) :=
        let aSec : B.obj.obj (op V) :=
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{w} (F := 𝟭 D) ψ)).val.app (op V) s
        let ξB : (Lα.X 0).val.obj (op V) :=
          e₀.val.app (op V)
            (cotangentSheafGenerator α 0 V (MvPolynomial.X aSec) -
              cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
        let ξC : (X.X 0).val.obj (op V) :=
          (toUnderlying.hom.app (X.X 0)).hom.app (op V) ((flatB.map ηF).hom.app (op V) ξB)
        ξC
  let u := ringedCotangentCompositionChainMap α β
  let T := CochainComplex.mappingCone (-u)
  let L := cotangentCochainComplexOfSheafMap β
  let ι := kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 D) ψ)
  ∀ (k : ∀ n, L.homology n ≅ T.homology n) (b : cotangentKernelInQuotientRing β ≅ L.homology (-1))
    (m : M ⟶ N) (a : X.X 0 ⟶ N) (v : N ⟶ T.opcycles (-1)),
    (∀ (V : D) (s : B.obj.obj (op V)) (z : (L.homology (-1)).val.obj (op V)),
      β.hom.app (op V) s = 0 →
      (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue β V s) =
        (L.homologyι (-1)).val.app (op V) z →
      ((k (-1)).hom ≫ T.homologyι (-1)).val.app (op V) z =
        ((CochainComplex.mappingCone.inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V)
          (ηF.val.app (op V) (e₀.val.app (op V)
            (cotangentSheafGenerator α 0 V (MvPolynomial.X s) -
             cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))))) →
    (∀ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)),
        β.hom.app (op V) (ι.val.app (op V) s) = 0 ∧
        (L.pOpcycles (-1)).val.app (op V)
          (cotangentConormalCycleValue β V (ι.val.app (op V) s)) =
        (L.homologyι (-1)).val.app (op V) (b.hom.val.app (op V) (ηβ.val.app (op V) s))) →
    (∀ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)),
      m.val.app (op V) (kM.hom.val.app (op V) (ηβ.val.app (op V) s)) =
        a.val.app (op V) (ξ V s)) →
    a ≫ v = (CochainComplex.mappingCone.inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1) →
    m ≫ v = ((kM.inv ≫ b.hom) ≫ (k (-1)).hom) ≫ T.homologyι (-1) := by
  intro g F
  let : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro X ψ
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro ηβ adj Lα e₀ toUnderlying ηF flatB ξ u T L ι k b m a v hk hb hj₁ hv
  apply conormalKernelGenerators_ext β kM
  intro V s
  obtain ⟨hs, hz⟩ := hb V s
  with_reducible have hh := hk V _ _ hs hz
  let y : B.obj.obj (op V) := (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 D) ψ)).val.app (op V) s
  let x : (Lα.X 0).val.obj (op V) := e₀.val.app (op V) (cotangentSheafGenerator α 0 V (MvPolynomial.X y) -
    cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
  have hconv := ringMapUnitValue β (M := Lα.X 0) (N := X.X 0) (P := T.opcycles (-1)) ηF
    ((CochainComplex.mappingCone.inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)) V x
  have eq : kM.hom ≫ ((kM.inv ≫ b.hom) ≫ (k (-1)).hom) ≫ T.homologyι (-1) =
      b.hom ≫ (k (-1)).hom ≫ T.homologyι (-1) := by simp
  refine Eq.trans ?_ (congrArg (fun t => t.val.app (op V) (ηβ.val.app (op V) s)) eq).symm
  with_reducible have hhc := hh.trans hconv
  with_reducible refine Eq.trans ?_ hhc.symm
  have heval := congrArg (fun z => z.val.app (op V) (ξ V s)) hv
  have hm := congrArg (v.val.app (op V)) (hj₁ V s)
  with_reducible have heq := hm.trans heval
  let z := kM.hom.val.app (op V) (ηβ.val.app (op V) s)
  have hmv : (m ≫ v).val.app (op V) z = v.val.app (op V) (m.val.app (op V) z) := rfl
  with_reducible exact hmv.trans heq

/-- The normalized cochain comparison intertwines both the composition
map and the quotient map, with the same polynomial resolution. -/
theorem ringedComparison_squares {A B C : Sheaf J CommRingCat.{w}}
    (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]
    {M G : SheafOfModules.{w} (ringCatSheaf C)} (d : M ⟶ G)
    (kM : cotangentKernelInQuotientRing.{w} β ≅ M) :
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)
    let E := SheafOfModules.{w} (ringCatSheaf C)
    let L := cotangentCochainComplexOfSheafMap β
    let Y := cotangentCochainComplexOfSheafMap (α ≫ β)
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    let K := (cochainDoubleFunctor E (-1)).obj (Arrow.mk d)
    ∀ (p : X ⟶ (CochainComplex.singleFunctor E 0).obj G)
      (c : Q.obj Y ⟶ Q.obj K)
      (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj (Q.obj L) ≅
        ((DerivedCategory.singleFunctor E 0).obj (cotangentKernelInQuotientRing β))⟦(1 : ℤ)⟧)
      (ι : (CochainComplex.singleFunctor E 0).obj G ⟶ K)
      (π : K ⟶ (CochainComplex.singleFunctor E (-1)).obj M),
      isRingedConormalCochainComparison α β d kM p c →
      isCotangentConormalTruncation β e →
      ι.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
        (doubleXIso₁ d h (by decide)).inv →
      π.f (-1) = (doubleXIso₀ d h).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv →
      Q.map (ringedCotangentCompositionChainMap α β) ≫ c = Q.map p ≫ Q.map ι ∧
      ∃ (r : (cotangentTowerRow α β).X₃ ⟶ L)
        (a : towerStages α.hom β.hom ⋙ towerRightAug α.hom β.hom ⟶
          presheafCotangentAugmentedStages (α.hom ≫ β.hom)),
        IsCotangentTowerComparison α β r ∧
        Q.map (towerMiddleCochainMap α β a) ≫ c ≫ Q.map π =
          Q.map (cotangentTowerRow α β).g ≫ Q.map r ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app (Q.obj L) ≫ e.hom ≫
          ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).hom.app
            (cotangentKernelInQuotientRing β) ≫ (DerivedCategory.singleFunctor E (-1)).map kM.hom := by
  intro g F
  let : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro X E L Y h K p c e ι π hc he hι hπ
  let u := ringedCotangentCompositionChainMap α β
  let T := CochainComplex.mappingCone (-u)
  let φ := biprod.lift p (-u)
  let H := CochainComplex.mappingCone φ
  let πH := H.πTruncGE (-1)
  delta isRingedConormalCochainComparison at hc
  obtain ⟨_, j, hj, hj₀, hj₁, hc⟩ := hc
  constructor
  · exact conormalRoof_ambient d u p c πH j ι hj hι hj₀ hc
  obtain ⟨k, ⟨r, a, W, q, t, l, hr, hq, ht, hlq, hlt, hkt⟩, hk⟩ := exists_ringMapConeRoof α β
  obtain ⟨b, hb₀, hb⟩ := exists_normalizedKernelProjection β he
  refine ⟨r, a, hr, ?_⟩
  let z := (DerivedCategory.TStructure.t.truncGEπ (-1)).app (Q.obj L) ≫ e.hom ≫
    ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).hom.app (cotangentKernelInQuotientRing β)
  have hn := projection_retraction_single kM b.hom z hb₀
  have goal := conormalRoof_immersion (W := W) (B := (cotangentTowerRow α β).X₂) d (-u) p j π (kM.inv ≫ b.hom) (k (-1)) hj₀ hπ
  suffices hgen : ∀ v : (H.truncGE (-1)).X (-1) ⟶ T.opcycles (-1),
      (CochainComplex.mappingCone.inl φ).v 0 (-1) rfl ≫ πH.f (-1) ≫ v =
        (CochainComplex.mappingCone.inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1) →
      (doubleXIso₀ d h).inv ≫ j.f (-1) ≫ v =
        ((kM.inv ≫ b.hom) ≫ (k (-1)).hom) ≫ T.homologyι (-1) by
    have ev := goal hgen q t l (towerMiddleCochainMap α β a)
      (z ≫ (DerivedCategory.singleFunctor E (-1)).map kM.hom) c hq ht hkt hlt hn hc
    rw [hlq, Q.map_comp, Category.assoc] at ev
    dsimp only [z] at ev
    rw [Category.assoc, Category.assoc] at ev
    exact ev
  intro v hv
  have hv' : ((CochainComplex.mappingCone.inl φ).v 0 (-1) rfl ≫ πH.f (-1)) ≫ v =
      (CochainComplex.mappingCone.inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1) := by
    rw [Category.assoc, hv]
  refine (Category.assoc (doubleXIso₀ d h).inv (j.f (-1)) v).symm.trans ?_
  let m : M ⟶ (H.truncGE (-1)).X (-1) := (doubleXIso₀ d h).inv ≫ j.f (-1)
  let x : X.X 0 ⟶ (H.truncGE (-1)).X (-1) := (CochainComplex.mappingCone.inl φ).v 0 (-1) rfl ≫ πH.f (-1)
  with_reducible have htrans := conormalGenerator_transport α β kM k b m x v hk hb
  with_reducible exact htrans hj₁ hv'
end HodgeAtoms.Stack
