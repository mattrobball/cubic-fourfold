module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The unit at a tensor product, followed by the image of `inv μ_L`, equals the tensor of
units followed by `μ_R`. -/
lemma adj_unit_comp_inv_μ
    {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {D : Type*} [Category* D] [CartesianMonoidalCategory D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Monoidal] [R.Monoidal] (A B : C) :
    adj.unit.app (A ⊗ B) ≫ R.map (inv (Functor.LaxMonoidal.μ L A B)) =
      (adj.unit.app A ⊗ₘ adj.unit.app B) ≫ Functor.LaxMonoidal.μ R (L.obj A) (L.obj B) := by
  have hinv : inv (Functor.LaxMonoidal.μ L A B) = Functor.OplaxMonoidal.δ L A B :=
    IsIso.inv_eq_of_hom_inv_id (Functor.Monoidal.μ_δ L A B)
  rw [hinv, ← cancel_mono (Functor.OplaxMonoidal.δ R (L.obj A) (L.obj B)),
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ]
  erw [Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, Functor.OplaxMonoidal.δ_fst, ← R.map_comp,
      Functor.OplaxMonoidal.δ_fst]
    erw [tensorHom_fst]
    exact (adj.unit.naturality (fst A B)).symm
  · rw [Category.assoc, Category.assoc, Functor.OplaxMonoidal.δ_snd, ← R.map_comp,
      Functor.OplaxMonoidal.δ_snd]
    erw [tensorHom_snd]
    exact (adj.unit.naturality (snd A B)).symm

/-- The Type-level bilinear pairing is natural in both module arguments. -/
lemma bilinearSheafMap_naturality
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    {M M' N N' : SheafOfModules.{w} (ringCatSheaf R)}
    (g : M ⟶ M') (h : N ⟶ N') :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    moduleTensorBilinearSheafMap R M N ≫ U.map (g ⊗ₘ h) =
      (U.map g ⊗ₘ U.map h) ≫ moduleTensorBilinearSheafMap R M' N' := by
  intro U
  apply Sheaf.hom_ext
  ext W p
  rcases p with ⟨m, n⟩
  have h1 : (moduleTensorBilinearSheafMap R M N).hom.app W (m, n) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N).app W
        (m ⊗ₜ[↑(R.obj.obj W)] n) :=
    (moduleTensorBilinearSheafMap_app_tmul R M N W m n).trans
      (by rw [TauCeti.SheafOfModules.forget_μ,
        TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]; rfl)
  have h2 : (moduleTensorBilinearSheafMap R M' N').hom.app W
      ((g.val.app W) m, (h.val.app W) n) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M' N').app W
        (((g.val.app W) m) ⊗ₜ[↑(R.obj.obj W)] ((h.val.app W) n)) :=
    (moduleTensorBilinearSheafMap_app_tmul R M' N' W ((g.val.app W) m) ((h.val.app W) n)).trans
      (by rw [TauCeti.SheafOfModules.forget_μ,
        TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]; rfl)
  have hnat := congrArg (fun k => (k.app W).hom (m ⊗ₜ[↑(R.obj.obj W)] n))
    (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget (ringCatSheaf R)) g h)
  change ((g ⊗ₘ h).val.app W) ((moduleTensorBilinearSheafMap R M N).hom.app W (m, n)) =
    (moduleTensorBilinearSheafMap R M' N').hom.app W ((g.val.app W) m, (h.val.app W) n)
  rw [h1, h2]
  exact hnat.symm

private lemma forget_μ_comp_tensorUnderlyingIso_hom_symm
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    {M N T : SheafOfModules.{w} (ringCatSheaf R)}
    (p : M.val ⊗ N.val ⟶
      (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj T.val) :
    Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N ≫
      (SheafOfModules.forget (ringCatSheaf R)).map
        ((M.tensorUnderlyingIso N).hom ≫
          ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
            (M.val ⊗ N.val) T).symm p) = p := by
  rw [TauCeti.SheafOfModules.forget_μ,
    TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
  let adj := PresheafOfModules.sheafificationAdjunction.{w} (𝟙 (ringCatSheaf R).obj)
  let Rfun := SheafOfModules.forget (ringCatSheaf R) ⋙
    PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)
  change (adj.unit.app (M.val ⊗ N.val) ≫ Rfun.map (M.tensorUnderlyingIso N).inv) ≫
      Rfun.map ((M.tensorUnderlyingIso N).hom ≫ (adj.homEquiv (M.val ⊗ N.val) T).symm p) = p
  rw [Category.assoc, ← Rfun.map_comp, Iso.inv_hom_id_assoc]
  exact (adj.homEquiv_unit (M.val ⊗ N.val) T ((adj.homEquiv (M.val ⊗ N.val) T).symm p)).symm.trans
    (Equiv.apply_symm_apply _ p)

/-- The bilinear pairing of direct images, followed by the underlying map of `μ`, equals the
geometric product comparison followed by the direct image of the target pairing. -/
lemma RingedToposMorphism.bilinearSheafMap_comp_directImageMu
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (X Y : SheafOfModules.{w} (ringCatSheaf S)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts φ.geometric.R := inferInstance
    letI : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
    let G := moduleDirectImage φ
    moduleTensorBilinearSheafMap R (G.obj X) (G.obj Y) ≫
        U.map (moduleDirectImageLaxMonoidalMu φ X Y) =
      Functor.LaxMonoidal.μ φ.geometric.R (V.obj X) (V.obj Y) ≫
        φ.geometric.R.map (moduleTensorBilinearSheafMap S X Y) := by
  intro U V G
  letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts φ.geometric.R := inferInstance
  letI : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  apply Sheaf.hom_ext
  ext W p
  rcases p with ⟨m, n⟩
  have h1 : (moduleTensorBilinearSheafMap R (G.obj X) (G.obj Y)).hom.app W (m, n) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) (G.obj X) (G.obj Y)).app W
        (m ⊗ₜ[↑(R.obj.obj W)] n) :=
    (moduleTensorBilinearSheafMap_app_tmul R (G.obj X) (G.obj Y) W m n).trans
      (by rw [TauCeti.SheafOfModules.forget_μ,
        TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]; rfl)
  let pPresheaf : ((G.obj X).val ⊗ (G.obj Y).val) ⟶
      (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj (G.obj (X ⊗ Y)).val :=
    { app V := moduleDirectImageLaxMonoidalMuPresheafApp φ X Y V
      naturality {_ _} g := moduleDirectImageLaxMonoidalMuPresheafNaturality φ X Y g }
  have hforget :
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) (G.obj X) (G.obj Y) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (moduleDirectImageLaxMonoidalMu φ X Y) =
      pPresheaf :=
    forget_μ_comp_tensorUnderlyingIso_hom_symm R pPresheaf
  have happ := congrArg (fun k => (k.app W).hom (m ⊗ₜ[↑(R.obj.obj W)] n)) hforget
  change ((moduleDirectImageLaxMonoidalMu φ X Y).val.app W)
      ((moduleTensorBilinearSheafMap R (G.obj X) (G.obj Y)).hom.app W (m, n)) = _
  rw [h1]
  refine happ.trans ?_
  change (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear φ X Y W))
      (m ⊗ₜ[↑(R.obj.obj W)] n) = _
  erw [TensorProduct.lift.tmul]
  rfl

private lemma U_map_unit
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let B := (ringedInverseImage f).obj R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let φ₀ : RingedToposMorphism R B := { geometric := f, structureMap := 𝟙 _ }
    let a := moduleInverseImageDirectImageAdjunction φ₀
    U.map (a.unit.app M) = f.adj.unit.app (U.obj M) := by
  intro B U φ₀ a
  apply Sheaf.hom_ext
  ext W x
  rfl

private lemma moduleDirectImageLaxMonoidal_μ_rhs
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (X Y : SheafOfModules.{w} (ringCatSheaf S)) :
    letI := moduleDirectImageLaxMonoidal R S φ
    Functor.LaxMonoidal.μ (moduleDirectImage φ) X Y =
      moduleDirectImageLaxMonoidalMu φ X Y := rfl

attribute [local irreducible] sheafCommRingEquivCommRingObj ringedInverseImage
  moduleDirectImageLaxMonoidal

/-- The geometric adjoint of the target pure-tensor pairing, after inverse product comparison,
is the source pairing followed by the module-adjunction units and direct-image tensor map. -/
@[blueprint "module_inverse_image_tensor_pairing_rhs_transpose"]
theorem moduleInverseImageTensorPairingRhsTranspose
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (f : GeometricMorphism J K)
    (M N : SheafOfModules.{w} (ringCatSheaf R)) :
    let B := (ringedInverseImage f).obj R
    let L := moduleInverseImage f R
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})
    let V := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    let φ₀ : RingedToposMorphism R B := { geometric := f, structureMap := 𝟙 _ }
    let G := moduleDirectImage φ₀
    let a := moduleInverseImageDirectImageAdjunction φ₀
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
    letI := moduleDirectImageLaxMonoidal R B φ₀
    let k := (a.unit.app M ⊗ₘ a.unit.app N) ≫
      Functor.LaxMonoidal.μ G (L.obj M) (L.obj N)
    f.adj.homEquiv (U.obj M ⊗ U.obj N) (V.obj (L.obj M ⊗ L.obj N))
      (inv (Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N)) ≫
        moduleTensorBilinearSheafMap B (L.obj M) (L.obj N)) =
      moduleTensorBilinearSheafMap R M N ≫ U.map k := by
  intro B L U V φ₀ G a k
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.L
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts f.R
  let bB : f.L.obj (U.obj M) ⊗ f.L.obj (U.obj N) ⟶ V.obj (L.obj M ⊗ L.obj N) :=
    moduleTensorBilinearSheafMap B (L.obj M) (L.obj N)
  have hLHS :
      f.adj.homEquiv (U.obj M ⊗ U.obj N) (V.obj (L.obj M ⊗ L.obj N))
        (inv (Functor.LaxMonoidal.μ f.L (U.obj M) (U.obj N)) ≫ bB) =
      (f.adj.unit.app (U.obj M) ⊗ₘ f.adj.unit.app (U.obj N)) ≫
        Functor.LaxMonoidal.μ f.R (f.L.obj (U.obj M)) (f.L.obj (U.obj N)) ≫
        f.R.map bB := by
    rw [f.adj.homEquiv_unit, f.R.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ f.R.map bB) (adj_unit_comp_inv_μ f.adj (U.obj M) (U.obj N))).trans
      (Category.assoc _ _ _)
  have hRHS :
      moduleTensorBilinearSheafMap R M N ≫ U.map k =
      (f.adj.unit.app (U.obj M) ⊗ₘ f.adj.unit.app (U.obj N)) ≫
        Functor.LaxMonoidal.μ f.R (f.L.obj (U.obj M)) (f.L.obj (U.obj N)) ≫
        f.R.map bB := by
    let uM : M ⟶ G.obj (L.obj M) := a.unit.app M
    let uN : N ⟶ G.obj (L.obj N) := a.unit.app N
    have hk : k = (uM ⊗ₘ uN) ≫ moduleDirectImageLaxMonoidalMu φ₀ (L.obj M) (L.obj N) :=
      congrArg ((uM ⊗ₘ uN) ≫ ·) (moduleDirectImageLaxMonoidal_μ_rhs R B φ₀ (L.obj M) (L.obj N))
    have hstep1 :
        moduleTensorBilinearSheafMap R M N ≫ U.map k =
        (U.map uM ⊗ₘ U.map uN) ≫
          moduleTensorBilinearSheafMap R (G.obj (L.obj M)) (G.obj (L.obj N)) ≫
          U.map (moduleDirectImageLaxMonoidalMu φ₀ (L.obj M) (L.obj N)) := by
      rw [hk, U.map_comp, ← Category.assoc, bilinearSheafMap_naturality R uM uN, Category.assoc]
    have hstep2 :
        moduleTensorBilinearSheafMap R (G.obj (L.obj M)) (G.obj (L.obj N)) ≫
          U.map (moduleDirectImageLaxMonoidalMu φ₀ (L.obj M) (L.obj N)) =
        Functor.LaxMonoidal.μ f.R (V.obj (L.obj M)) (V.obj (L.obj N)) ≫
          f.R.map (moduleTensorBilinearSheafMap B (L.obj M) (L.obj N)) :=
      RingedToposMorphism.bilinearSheafMap_comp_directImageMu R B φ₀ (L.obj M) (L.obj N)
    have huM : U.map uM = f.adj.unit.app (U.obj M) := U_map_unit R f M
    have huN : U.map uN = f.adj.unit.app (U.obj N) := U_map_unit R f N
    rw [hstep1, hstep2]
    exact congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) huM huN)
  exact hLHS.trans hRHS.symm

/-- The transpose under a monoidal adjunction of `inv μ_L` followed by a tensor of maps and a
binary operation is the tensor of the transposes followed by `μ_R` and the image of the
operation. -/
theorem adj_homEquiv_product_transpose
    {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {D : Type*} [Category* D] [CartesianMonoidalCategory D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.Monoidal] [R.Monoidal]
    {A B : C} {X Y Z : D}
    (f : L.obj A ⟶ X) (g : L.obj B ⟶ Y) (q : X ⊗ Y ⟶ Z) :
    adj.homEquiv (A ⊗ B) Z
        (inv (Functor.LaxMonoidal.μ L A B) ≫ (f ⊗ₘ g) ≫ q) =
      ((adj.homEquiv A X f) ⊗ₘ (adj.homEquiv B Y g)) ≫
        Functor.LaxMonoidal.μ R X Y ≫ R.map q := by
  have hμ : Functor.LaxMonoidal.μ R (L.obj A) (L.obj B) ≫ R.map (f ⊗ₘ g) =
      (R.map f ⊗ₘ R.map g) ≫ Functor.LaxMonoidal.μ R X Y :=
    (Functor.LaxMonoidal.μ_natural R f g).symm
  rw [adj.homEquiv_unit, R.map_comp, R.map_comp,
    ← Category.assoc (adj.unit.app (A ⊗ B)) (R.map (inv (Functor.LaxMonoidal.μ L A B)))
      (R.map (f ⊗ₘ g) ≫ R.map q),
    adj_unit_comp_inv_μ adj A B,
    Category.assoc (adj.unit.app A ⊗ₘ adj.unit.app B)
      (Functor.LaxMonoidal.μ R (L.obj A) (L.obj B)) (R.map (f ⊗ₘ g) ≫ R.map q),
    ← Category.assoc (Functor.LaxMonoidal.μ R (L.obj A) (L.obj B)) (R.map (f ⊗ₘ g)) (R.map q),
    hμ,
    Category.assoc (R.map f ⊗ₘ R.map g) (Functor.LaxMonoidal.μ R X Y) (R.map q),
    adj.homEquiv_unit A X f, adj.homEquiv_unit B Y g,
    ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc (adj.unit.app A ⊗ₘ adj.unit.app B) (R.map f ⊗ₘ R.map g)
      (Functor.LaxMonoidal.μ R X Y ≫ R.map q)]

end CategoryTheory.Sheaf
