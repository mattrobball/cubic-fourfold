module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.Algebra.Homology.Precylinder
public import Mathlib.CategoryTheory.Localization.OfQuotient

@[expose] public section

open CategoryTheory Limits HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.restricted_quotient_localization"]
theorem restricted_quotient_localization :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let K := HomotopyCategory A (ComplexShape.up ℤ)
    let P : ObjectProperty K := fun X =>
      CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)
    let q : CochainComplex A ℤ ⥤ K := HomotopyCategory.quotient A (ComplexShape.up ℤ)
    let Pc := P.inverseImage q
    let qp : Pc.FullSubcategory ⥤ P.FullSubcategory :=
      P.lift (Pc.ι ⋙ q) (fun X => X.property)
    let Wh :=
      (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)).inverseImage Pc.ι
    qp.IsLocalization Wh := by
  intro A K P q Pc qp Wh
  have hEssSurj : qp.EssSurj := by
    apply Functor.essSurj_of_surj
    intro Y
    exact ⟨⟨Y.obj.as, Y.property⟩, rfl⟩
  have hFull : qp.Full := by
    constructor
    intro X Y f
    exact ⟨Pc.homMk f.hom.out, by
      ext
      exact HomotopyCategory.quotient_map_out f.hom⟩
  haveI := hEssSurj
  haveI := hFull
  have hinverts : Wh.IsInvertedBy qp := by
    intro X Y f hf
    have hq : IsIso (q.map f.hom) :=
      HomotopyCategory.quotient_inverts_homotopyEquivalences A (ComplexShape.up ℤ) f.hom hf
    exact (ObjectProperty.isIso_hom_iff (qp.map f)).1 hq
  have hcyl : ∀ ⦃X Y : Pc.FullSubcategory⦄ (f₀ f₁ : X ⟶ Y),
      qp.map f₀ = qp.map f₁ →
      ∃ (P : HomotopicalAlgebra.Precylinder X) (_ : P.LeftHomotopy f₀ f₁), Wh P.π := by
    intro X Y f₀ f₁ hq
    have hHom : Homotopy f₀.hom f₁.hom :=
      HomotopyCategory.homotopyOfEq f₀.hom f₁.hom (congrArg (fun g => P.ι.map g) hq)
    have hc : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
      fun j => ⟨j - 1, ComplexShape.up_mk _ _ (sub_add_cancel j 1)⟩
    have flat_biprod : ∀ {F G : A}, Flat R F → Flat R G → Flat R (F ⊞ G) := by
      intro F G hF hG
      let H₁ : A ⥤ A := tensorLeft F
      let H₂ : A ⥤ A := tensorLeft G
      have : HasBinaryBiproducts (A ⥤ A) := HasBinaryBiproducts.of_hasBinaryProducts
      have : PreservesBinaryBiproducts (curriedTensor A) :=
        preservesBinaryBiproducts_of_preservesBiproducts _
      have e : tensorLeft (F ⊞ G) ≅ H₁ ⊞ H₂ := (curriedTensor A).mapBiprod F G
      have eL : (pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨WalkingPair.left⟩ ≅ H₁ :=
        flipCompEvaluation _ _
      have eR : (pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨WalkingPair.right⟩ ≅ H₂ :=
        flipCompEvaluation _ _
      have hF₁ : PreservesFiniteLimits H₁ := hF.1
      have hF₂ : PreservesFiniteColimits H₁ := hF.2
      have hG₁ : PreservesFiniteLimits H₂ := hG.1
      have hG₂ : PreservesFiniteColimits H₂ := hG.2
      refine ⟨?_, ?_⟩
      · have : PreservesFiniteLimits (pair H₁ H₂).flip :=
          preservesFiniteLimits_of_evaluation _ (fun k => by
            rcases k with ⟨_ | _⟩
            · exact preservesFiniteLimits_of_natIso eL.symm
            · exact preservesFiniteLimits_of_natIso eR.symm)
        exact preservesFiniteLimits_of_natIso
          (e ≪≫ biprod.isoProd H₁ H₂ ≪≫ limitIsoFlipCompLim (pair H₁ H₂)).symm
      · have : PreservesFiniteColimits (pair H₁ H₂).flip :=
          preservesFiniteColimits_of_evaluation _ (fun k => by
            rcases k with ⟨_ | _⟩
            · exact preservesFiniteColimits_of_natIso eL.symm
            · exact preservesFiniteColimits_of_natIso eR.symm)
        exact preservesFiniteColimits_of_natIso
          (e ≪≫ biprod.isoCoprod H₁ H₂ ≪≫ colimitIsoFlipCompColim (pair H₁ H₂)).symm
    have flat_of_iso : ∀ {F G : A}, (F ≅ G) → Flat R F → Flat R G :=
      fun e hF => (exactFunctor _ _).prop_of_iso ((tensoringLeft _).mapIso e) hF
    have hPcCyl : Pc X.obj.cylinder := by
      haveI : CochainComplex.IsKFlat X.obj := X.property.1
      have hKFlatCyl : CochainComplex.IsKFlat X.obj.cylinder :=
        CochainComplex.isKFlat_of_homotopyEquiv
          (HomologicalComplex.cylinder.homotopyEquiv X.obj hc).symm
      have hFlatCyl : ∀ n, Flat R (X.obj.cylinder.X n) := by
        intro n
        have hij : (ComplexShape.up ℤ).Rel n (n + 1) := ComplexShape.up_mk _ _ rfl
        have h1 : Flat R ((X.obj ⊞ X.obj).X n) :=
          flat_of_iso (HomologicalComplex.biprodXIso X.obj X.obj n).symm
            (flat_biprod (X.property.2 n) (X.property.2 n))
        have h2 : Flat R (X.obj.X (n + 1) ⊞ (X.obj ⊞ X.obj).X n) :=
          flat_biprod (X.property.2 (n + 1)) h1
        exact flat_of_iso
          (homotopyCofiber.XIsoBiprod (biprod.lift (𝟙 X.obj) (-𝟙 X.obj)) n (n + 1) hij).symm h2
      exact ⟨hKFlatCyl, hFlatCyl⟩
    let P₀ := HomologicalComplex.precylinder X.obj
    let Q := P₀.toFullSubcategory hPcCyl
    refine ⟨Q, ⟨Pc.homMk (HomologicalComplex.cylinder.desc f₀.hom f₁.hom hHom), ?_, ?_⟩, ?_⟩
    · apply ObjectProperty.hom_ext
      exact HomologicalComplex.cylinder.ι₀_desc _ _ hHom
    · apply ObjectProperty.hom_ext
      exact HomologicalComplex.cylinder.ι₁_desc _ _ hHom
    · exact ⟨HomologicalComplex.cylinder.homotopyEquiv X.obj hc, rfl⟩
  exact Functor.isLocalization_of_essSurj_of_full_of_exists_cylinders qp Wh hinverts hcyl

end
