module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.adjoint_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cone_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cone_value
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


/-- Polynomial cotangent cochains vanish above degree zero. -/
theorem cotangentComplex_positive {A B : Sheaf J CommRingCat.{w}} (α : A ⟶ B)
    (n : ℤ) (hn : 0 < n) : IsZero ((cotangentCochainComplexOfSheafMap α).X n) := by
  apply HomologicalComplex.isZero_extend_X
  intro m hm
  rw [ComplexShape.embeddingDownNat_f] at hm
  omega

/-- A section obtained by the unit of scalar extension represents the
same element after passing to underlying sheaves on the fixed site. -/
theorem ringMapUnitValue {B C : Sheaf J CommRingCat.{w}} (β : B ⟶ C)
    {M : SheafOfModules.{w} (ringCatSheaf B)}
    {N P : SheafOfModules.{w} (ringCatSheaf C)}
    (η : M ⟶ (Sheaf.moduleDirectImage (ringedToposMorphismOfRingMap β)).obj N)
    (q : N ⟶ P) (V : D) (x : M.val.obj (op V)) :
    let g := ringedToposMorphismOfRingMap β
    let cmp := eqToIso (Sheaf.moduleDirectImage_comp_underlying g)
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    q.val.app (op V) (η.val.app (op V) x) =
      q.val.app (op V) ((cmp.hom.app N).hom.app (op V) ((flatB.map η).hom.app (op V) x)) := by
  intro g cmp flatB
  exact congrArg (q.val.app (op V)) (moduleDirectImage_comp_underlying_apply g N
    (op V) (η.val.app (op V) x)).symm

section
open HomologicalComplex CochainComplex CochainComplex.mappingCone
/-- Local formulas for the homology inclusion and smooth projection
determine a derived roof with the specified components. -/
theorem exists_conormalConeRoof
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {M G : SheafOfModules.{w} (ringCatSheaf B)}
    (i : cotangentKernelInQuotientRing φ ≅ M) (d : M ⟶ G)
    {X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf B)) ℤ}
    (p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G) (u : X ⟶ Y)
    (hp : QuasiIso p) (hx : IsZero (X.X 1)) (hT : ∀ n, 0 < n → IsZero ((mappingCone u).X n))
    (ht : IsZero ((mappingCone u).homology 0)) (k : M ≅ (mappingCone u).homology (-1)) :
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B)
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w} (F := 𝟭 C) ψ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C) ψ).unit.app
      (cotangentKernelInSourceRing φ)
    let G0 := (CochainComplex.singleFunctor _ 0).obj G
    let a := singleObjXSelf (ComplexShape.up ℤ) 0 G
    let f := biprod.lift p u
    let H := mappingCone f
    let T := mappingCone u
    let K := H.truncGE (-1)
    let π := H.πTruncGE (-1)
    let g := a.inv ≫ (biprod.inl : G0 ⟶ G0 ⊞ Y).f 0 ≫ (inr f).f 0 ≫ π.f 0
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∀ (ξ : ∀ V : C, (cotangentKernelInSourceRing φ).val.obj (op V) → (X.X 0).val.obj (op V)),
      (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        let z := i.hom.val.app (op V) (η.val.app (op V) s)
        ((k.hom ≫ T.homologyι (-1)).val.app (op V)) z =
          ((inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V) (ξ V s) ∧
        (p.f 0 ≫ a.hom).val.app (op V) (ξ V s) = d.val.app (op V) z) →
      let Z := (cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)
      let l : Y ⟶ H := biprod.inr ≫ inr f
      ∃ c : DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj Z,
        IsIso (DerivedCategory.Q.map l) ∧
        ∃ j : Z ⟶ K, IsIso (DerivedCategory.Q.map j) ∧
        (doubleXIso₁ d h (by decide)).inv ≫ j.f 0 = g ∧
        (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
          ((doubleXIso₀ d h).inv ≫ j.f (-1)).val.app (op V)
            (i.hom.val.app (op V) (η.val.app (op V) s)) =
          ((inl f).v 0 (-1) rfl ≫ π.f (-1)).val.app (op V) (ξ V s)) ∧
        c ≫ DerivedCategory.Q.map j = DerivedCategory.Q.map l ≫ DerivedCategory.Q.map π := by
  intro ψ
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 C) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro η G0 a f H T K π g h ξ hv
  obtain ⟨j, hj, h₀, h₁⟩ := exists_doubleConeOfGenerators φ i d p u hx hT ht k ξ hv
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ j).2 hj
  obtain ⟨c, hc, hc'⟩ := exists_mappingCone_truncation_roof p u j hi
  dsimp only [cochainDoubleFunctor, Arrow.mk_hom, show (-1 : ℤ) + 1 = 0 by rfl]
  exact ⟨c, hc, j, hi, h₀, h₁, hc'⟩
end

set_option backward.isDefEq.respectTransparency true in
/-- The smooth projection and the normalized conormal truncation give
the prescribed derived comparison once the differential agrees on generators. -/
theorem exists_ringedConormalCochainComparison {A B C : Sheaf J CommRingCat.{w}}
    (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]
    {M G : SheafOfModules.{w} (ringCatSheaf C)} (d : M ⟶ G)
    (kM : cotangentKernelInQuotientRing.{w} β ≅ M) :
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)
    ∀ p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G, QuasiIso p →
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
  ∀ {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap β)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing β))⟦(1 : ℤ)⟧},
    isCotangentConormalTruncation β e →
    (∀ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)),
      (p.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom).val.app (op V) (ξ V s) =
        d.val.app (op V) (kM.hom.val.app (op V) (ηβ.val.app (op V) s))) →
    ∃ c, isRingedConormalCochainComparison α β d kM p c := by
  intro g F
  let : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro X p hp ψ
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro ηβ adj Lα e₀ toUnderlying ηF flatB ξ e he hd
  let u := ringedCotangentCompositionChainMap α β
  let T := CochainComplex.mappingCone (-u)
  have hx (n : ℤ) (hn : 0 < n) : IsZero (X.X n) :=
    F.map_isZero (cotangentComplex_positive α n hn)
  have hT (n : ℤ) (hn : 0 < n) : IsZero (T.X n) :=
    (CochainComplex.mappingCone.isZero_X_iff (-u) n).mpr
      ⟨hx _ (by omega), cotangentComplex_positive (α ≫ β) n hn⟩
  obtain ⟨k, hk⟩ := exists_ringMapConeHomology α β
  obtain ⟨b, hb⟩ := exists_normalizedKernelHomology β he
  have ht : IsZero (T.homology 0) := by
    have h := isLE_of_conormalTruncation e
    rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff] at h
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ 0).mp
      (h 0 (by decide))).of_iso (k 0).symm
  let j := kM.symm ≪≫ b ≪≫ k (-1)
  have hv := exists_conormalConeRoof β kM d p (-u) hp (hx 1 (by decide)) hT ht j ξ
  have roof := hv (by
    intro V s
    refine ⟨?_, hd V s⟩
    obtain ⟨hs, hz⟩ := hb V s
    have h := hk V _ _ hs hz
    have eq : kM.hom ≫ j.hom ≫ T.homologyι (-1) =
        b.hom ≫ (k (-1)).hom ≫ T.homologyι (-1) := by simp [j]
    refine (congrArg (fun t => t.val.app (op V) (ηβ.val.app (op V) s)) eq).trans ?_
    let y : B.obj.obj (op V) := (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 D) ψ)).val.app (op V) s
    let x : (Lα.X 0).val.obj (op V) := e₀.val.app (op V) (cotangentSheafGenerator α 0 V (MvPolynomial.X y) -
      cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
    have hconv := ringMapUnitValue β (M := Lα.X 0) (N := X.X 0) ηF
      ((CochainComplex.mappingCone.inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)) V x
    with_reducible have hc := h.trans hconv
    change ((k (-1)).hom ≫ T.homologyι (-1)).val.app (op V)
      (b.hom.val.app (op V) (ηβ.val.app (op V) s)) = _
    with_reducible exact hc)
  delta isRingedConormalCochainComparison
  with_reducible exact roof
end HodgeAtoms.Stack
