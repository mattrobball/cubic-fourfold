module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
variable [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace ScalarExtensionPresheaf

open MonoidalCategory PresheafOfModulesOfCommRing TensorProduct

variable {C : Type w} [SmallCategory C] {R S : Cᵒᵖ ⥤ CommRingCat.{w}}
  (φ : R ⋙ forget₂ CommRingCat RingCat.{w} ⟶ (𝟭 C).op ⋙ S ⋙ forget₂ CommRingCat RingCat.{w})

/-- The target ring presheaf, regarded as a presheaf of modules over the source. -/
noncomputable abbrev target : PresheafOfModulesOfCommRing.{w} R :=
  (PresheafOfModules.pushforward.{w} φ).obj
    (PresheafOfModules.unit (S ⋙ forget₂ CommRingCat RingCat.{w}))

variable (M : PresheafOfModulesOfCommRing.{w} R)

/-- The action of the target ring on the first factor of the sectionwise tensor product. -/
noncomputable instance tensorModule (X : Cᵒᵖ) :
    Module ((S ⋙ forget₂ CommRingCat RingCat.{w}).obj X) ((target φ ⊗ M).presheaf.obj X) := by
  letI : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
  exact (inferInstance : Module (S.obj X) (TensorProduct (R.obj X) (S.obj X) (M.obj X)))

/-- The pure tensor of a section of the target ring and a section of `M`. -/
noncomputable def tm {X : Cᵒᵖ} (b : S.obj X) (m : M.obj X) : (target φ ⊗ M).presheaf.obj X :=
  (show (target φ).obj X from b) ⊗ₜ[R.obj X] m

/-- Extension of scalars on an object: the sectionwise tensor product with the target ring,
with the target ring acting on the first factor. -/
noncomputable def extObj : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat.{w}) :=
  PresheafOfModules.ofPresheaf (target φ ⊗ M).presheaf (by
    intro X Y f (s : S.obj X) x
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
      let b' : S.obj X := b
      change tm φ M (S.map f (s * b')) (M.map f m) =
        tm φ M (S.map f s * S.map f b') (M.map f m)
      rw [map_mul]
    | add x y hx hy =>
      erw [smul_add, map_add, map_add, smul_add, hx, hy])

variable {M} in
lemma extObj_hom_ext {N : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat.{w})}
    {f g : extObj φ M ⟶ N}
    (h : ∀ (X : Cᵒᵖ) (b : S.obj X) (m : M.obj X),
      (f.app X).hom (show (extObj φ M).obj X from tm φ M b m) =
        (g.app X).hom (show (extObj φ M).obj X from tm φ M b m)) : f = g := by
  ext X x
  refine TensorProduct.inductionOn
    (motive := fun x : (target φ ⊗ M).presheaf.obj X ↦
      (f.app X).hom (show (extObj φ M).obj X from x) =
        (g.app X).hom (show (extObj φ M).obj X from x)) x (h X) ?_
  intro x y hx hy
  exact (map_add (f.app X).hom _ _).trans
    ((congrArg₂ _ hx hy).trans (map_add (g.app X).hom _ _).symm)

variable {M} in
lemma whisker_smul {M' : PresheafOfModulesOfCommRing.{w} R} (g : M ⟶ M') (X : Cᵒᵖ)
    (s : (S ⋙ forget₂ CommRingCat RingCat.{w}).obj X) (x : (target φ ⊗ M).presheaf.obj X) :
    ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat.{w})).map
        (target φ ◁ g)).app X (s • x) =
      s • (show (target φ ⊗ M').presheaf.obj X from
        ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat.{w})).map
          (target φ ◁ g)).app X x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b m => rfl
  | add x y hx hy =>
    let x' : (target φ ⊗ M).presheaf.obj X := x
    let y' : (target φ ⊗ M).presheaf.obj X := y
    let h : (target φ ⊗ M).presheaf.obj X →+ (target φ ⊗ M').presheaf.obj X :=
      (ConcreteCategory.hom ((PresheafOfModules.toPresheaf
        (R ⋙ forget₂ CommRingCat RingCat.{w})).map (target φ ◁ g) |>.app X))
    change h (s • (x' + y')) = s • h (x' + y')
    change h (s • x') = s • h x' at hx
    change h (s • y') = s • h y' at hy
    rw [smul_add, map_add, map_add, smul_add, hx, hy]

variable {M} in
/-- Extension of scalars on a morphism. -/
noncomputable def extMap {M' : PresheafOfModulesOfCommRing.{w} R} (g : M ⟶ M') :
    extObj φ M ⟶ extObj φ M' :=
  PresheafOfModules.homMk
    ((PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat.{w})).map (target φ ◁ g))
    (fun X s x ↦ whisker_smul φ g X s x)

/-- Sectionwise extension of scalars along `φ`. -/
noncomputable def ext : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat.{w}) ⥤
    PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat.{w}) where
  obj M := extObj φ M
  map g := extMap φ g
  map_id _ := extObj_hom_ext φ fun _ _ _ ↦ rfl
  map_comp _ _ := extObj_hom_ext φ fun _ _ _ ↦ rfl

/-- The map `m ↦ 1 ⊗ m` into the restriction of the extension of scalars. -/
noncomputable def unitMap : M ⟶ (PresheafOfModules.pushforward.{w} φ).obj (extObj φ M) :=
  PresheafOfModules.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom
        { toFun := fun m ↦ tm φ M 1 m
          map_zero' := TensorProduct.tmul_zero _ _
          map_add' := fun x y ↦ TensorProduct.tmul_add _ _ _ }
      naturality := fun {X Y} f ↦ by
        ext m
        change tm φ M (X := Y) 1 (M.map f m) = tm φ M (S.map f 1) (M.map f m)
        rw [map_one] }
    (fun X r m ↦ (TensorProduct.smul_tmul (R := R.obj X) (R' := R.obj X) r
      (show (target φ).obj X from (1 : S.obj X)) m).symm)

variable {M} in
lemma descApp_smul {N : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat.{w})}
    (g : M ⟶ (PresheafOfModules.pushforward.{w} φ).obj N) (X : Cᵒᵖ)
    (s : (S ⋙ forget₂ CommRingCat RingCat.{w}).obj X) (x : (target φ ⊗ M).presheaf.obj X) :
    (letI : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
     letI : Module (R.obj X) (N.obj X) :=
       (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
     haveI : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
       IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
     (LinearMap.liftBaseChange (S.obj X)
       ((g.app X).hom : M.obj X →ₗ[R.obj X] N.obj X)).toAddMonoidHom :
       (target φ ⊗ M).presheaf.obj X →+ N.obj X) (s • x) =
      s • (letI : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
           letI : Module (R.obj X) (N.obj X) :=
             (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
           haveI : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
             IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
           (LinearMap.liftBaseChange (S.obj X)
             ((g.app X).hom : M.obj X →ₗ[R.obj X] N.obj X)).toAddMonoidHom :
             (target φ ⊗ M).presheaf.obj X →+ N.obj X) x := by
  let _ : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
  let _ : Module (R.obj X) (N.obj X) :=
    (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
  have _ : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let l : M.obj X →ₗ[R.obj X] N.obj X := (g.app X).hom
  let F : (target φ ⊗ M).presheaf.obj X →+ N.obj X :=
    (LinearMap.liftBaseChange (S.obj X) l).toAddMonoidHom
  change F (s • x) = s • F x
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    let b' : S.obj X := b
    let s' : S.obj X := s
    have hb : F ((s' * b') ⊗ₜ[R.obj X] m) = (s' * b') • (show N.obj X from (g.app X).hom m) :=
      LinearMap.liftBaseChange_tmul (R := R.obj X) (S.obj X) l (s' * b') m
    have hb0 : F (b' ⊗ₜ[R.obj X] m) = b' • (show N.obj X from (g.app X).hom m) :=
      LinearMap.liftBaseChange_tmul (R := R.obj X) (S.obj X) l b' m
    change F ((s' * b') ⊗ₜ[R.obj X] m) = s' • F (b' ⊗ₜ[R.obj X] m)
    rw [hb, hb0]
    exact mul_smul s' b' (show N.obj X from (g.app X).hom m)
  | add x y hx hy =>
    let x' : (target φ ⊗ M).presheaf.obj X := x
    let y' : (target φ ⊗ M).presheaf.obj X := y
    change F (s • (x' + y')) = s • F (x' + y')
    change F (s • x') = s • F x' at hx
    change F (s • y') = s • F y' at hy
    rw [smul_add, map_add, map_add, smul_add, hx, hy]

variable {M} in
lemma descApp_map {N : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat.{w})}
    (g : M ⟶ (PresheafOfModules.pushforward.{w} φ).obj N) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : (target φ ⊗ M).presheaf.obj X) :
    (letI : Algebra (R.obj Y) (S.obj Y) := RingHom.toAlgebra (φ.app Y).hom
     letI : Module (R.obj Y) (N.obj Y) :=
       (inferInstance : Module (R.obj Y) (((PresheafOfModules.pushforward.{w} φ).obj N).obj Y))
     haveI : IsScalarTower (R.obj Y) (S.obj Y) (N.obj Y) :=
       IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
     (LinearMap.liftBaseChange (S.obj Y)
       ((g.app Y).hom : M.obj Y →ₗ[R.obj Y] N.obj Y)).toAddMonoidHom :
       (target φ ⊗ M).presheaf.obj Y →+ N.obj Y) ((target φ ⊗ M).presheaf.map f x) =
      N.presheaf.map f ((letI : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
        letI : Module (R.obj X) (N.obj X) :=
          (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
        haveI : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
          IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        (LinearMap.liftBaseChange (S.obj X)
          ((g.app X).hom : M.obj X →ₗ[R.obj X] N.obj X)).toAddMonoidHom :
          (target φ ⊗ M).presheaf.obj X →+ N.obj X) x) := by
  let _ : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
  let _ : Module (R.obj X) (N.obj X) :=
    (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
  have _ : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Algebra (R.obj Y) (S.obj Y) := RingHom.toAlgebra (φ.app Y).hom
  let _ : Module (R.obj Y) (N.obj Y) :=
    (inferInstance : Module (R.obj Y) (((PresheafOfModules.pushforward.{w} φ).obj N).obj Y))
  have _ : IsScalarTower (R.obj Y) (S.obj Y) (N.obj Y) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let lX : M.obj X →ₗ[R.obj X] N.obj X := (g.app X).hom
  let lY : M.obj Y →ₗ[R.obj Y] N.obj Y := (g.app Y).hom
  let FX : (target φ ⊗ M).presheaf.obj X →+ N.obj X :=
    (LinearMap.liftBaseChange (S.obj X) lX).toAddMonoidHom
  let FY : (target φ ⊗ M).presheaf.obj Y →+ N.obj Y :=
    (LinearMap.liftBaseChange (S.obj Y) lY).toAddMonoidHom
  change FY ((target φ ⊗ M).presheaf.map f x) = N.presheaf.map f (FX x)
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    let b' : S.obj X := b
    have h : (show N.obj Y from (g.app Y).hom (M.map f m)) =
        N.map f (show N.obj X from (g.app X).hom m) :=
      PresheafOfModules.naturality_apply g f m
    have hY : FY ((S.map f b') ⊗ₜ[R.obj Y] (M.map f m)) =
        (S.map f b') • (show N.obj Y from (g.app Y).hom (M.map f m)) :=
      LinearMap.liftBaseChange_tmul (R := R.obj Y) (S.obj Y) lY (S.map f b') (M.map f m)
    have hX : FX (b' ⊗ₜ[R.obj X] m) = b' • (show N.obj X from (g.app X).hom m) :=
      LinearMap.liftBaseChange_tmul (R := R.obj X) (S.obj X) lX b' m
    change FY ((S.map f b') ⊗ₜ[R.obj Y] (M.map f m)) = N.map f (FX (b' ⊗ₜ[R.obj X] m))
    rw [hY, hX, h]
    exact (N.map_smul f b' _).symm
  | add x y hx hy =>
    erw [map_add, map_add, map_add, map_add, hx, hy]
    rfl

variable {M} in
/-- The morphism out of the extension of scalars attached to `g : M ⟶ φ_* N`. -/
noncomputable def desc {N : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat.{w})}
    (g : M ⟶ (PresheafOfModules.pushforward.{w} φ).obj N) : extObj φ M ⟶ N :=
  PresheafOfModules.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom
        (letI : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
         letI : Module (R.obj X) (N.obj X) :=
           (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
         haveI : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
           IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
         (LinearMap.liftBaseChange (S.obj X)
           ((g.app X).hom : M.obj X →ₗ[R.obj X] N.obj X)).toAddMonoidHom :
           (target φ ⊗ M).presheaf.obj X →+ N.obj X)
      naturality := fun {X Y} f ↦ by
        ext x
        exact descApp_map φ g f x }
    (fun X s x ↦ descApp_smul φ g X s x)

/-- Sectionwise extension of scalars is left adjoint to restriction of scalars. -/
noncomputable def adj : ext φ ⊣ PresheafOfModules.pushforward.{w} φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        { toFun := fun f ↦ unitMap φ M ≫ (PresheafOfModules.pushforward.{w} φ).map f
          invFun := fun g ↦ desc φ g
          left_inv := fun f ↦ extObj_hom_ext φ fun X b m ↦ by
            let M₀ : PresheafOfModulesOfCommRing.{w} R := M
            let _ : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
            let _ : Module (R.obj X) (N.obj X) :=
              (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
            have _ : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
              IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
            let l : M₀.obj X →ₗ[R.obj X] N.obj X :=
              ((unitMap φ M₀ ≫ (PresheafOfModules.pushforward.{w} φ).map f).app X).hom
            have hl := LinearMap.liftBaseChange_tmul (R := R.obj X) (S.obj X) l b m
            refine hl.trans ?_
            have h := map_smul (f.app X).hom
              (show (S ⋙ forget₂ CommRingCat RingCat.{w}).obj X from b)
              (show (extObj φ M).obj X from tm φ M 1 m)
            refine h.symm.trans ?_
            exact congrArg (f.app X).hom (congrArg (fun c : S.obj X ↦ tm φ M c m) (mul_one b))
          right_inv := fun g ↦ by
            ext X m
            let M₀ : PresheafOfModulesOfCommRing.{w} R := M
            let _ : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
            let _ : Module (R.obj X) (N.obj X) :=
              (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
            have _ : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
              IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
            let l : M₀.obj X →ₗ[R.obj X] N.obj X := (g.app X).hom
            exact LinearMap.liftBaseChange_one_tmul (R := R.obj X) (S.obj X) l m }
      homEquiv_naturality_left_symm := fun {M' M N} h g ↦ extObj_hom_ext φ fun X b m ↦ by
        let M'₀ : PresheafOfModulesOfCommRing.{w} R := M'
        let M₀ : PresheafOfModulesOfCommRing.{w} R := M
        let _ : Algebra (R.obj X) (S.obj X) := RingHom.toAlgebra (φ.app X).hom
        let _ : Module (R.obj X) (N.obj X) :=
          (inferInstance : Module (R.obj X) (((PresheafOfModules.pushforward.{w} φ).obj N).obj X))
        have _ : IsScalarTower (R.obj X) (S.obj X) (N.obj X) :=
          IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        let l1 : M'₀.obj X →ₗ[R.obj X] N.obj X := ((h ≫ g).app X).hom
        let l2 : M₀.obj X →ₗ[R.obj X] N.obj X := (g.app X).hom
        have h1 := LinearMap.liftBaseChange_tmul (R := R.obj X) (S.obj X) l1 b m
        have h2 := LinearMap.liftBaseChange_tmul (R := R.obj X) (S.obj X) l2 b ((h.app X).hom m)
        exact h1.trans h2.symm
      homEquiv_naturality_right := fun f g ↦
        (congrArg (unitMap φ _ ≫ ·) (Functor.map_comp _ f g)).trans
          (Category.assoc _ _ _).symm }

/-- On underlying presheaves of abelian groups, extension of scalars is the tensor product
with the target ring. -/
@[no_expose] noncomputable def extCompToPresheaf :
    ext φ ⋙ PresheafOfModules.toPresheaf (S ⋙ forget₂ CommRingCat RingCat.{w}) ≅
      tensorLeft (C := PresheafOfModulesOfCommRing.{w} R) (target φ) ⋙
        PresheafOfModules.toPresheaf (R ⋙ forget₂ CommRingCat RingCat.{w}) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    ext X x
    rfl)

end ScalarExtensionPresheaf

open MonoidalCategory in
/-- Left tensor on sheaves of modules is the sheafification of the sectionwise left tensor. -/
@[no_expose] noncomputable def tensorLeftIsoSheafification {A : Sheaf K CommRingCat.{w}}
    (U : SheafOfModules.{w} (ringCatSheaf A)) :
    tensorLeft U ≅ SheafOfModules.forget (ringCatSheaf A) ⋙
      tensorLeft (C := PresheafOfModules.{w} (ringCatSheaf A).obj) U.val ⋙
        PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf A).obj) :=
  NatIso.ofComponents (fun M ↦ U.tensorUnderlyingIso M) (fun {M M'} g ↦ by
    have h := SheafOfModules.tensorUnderlyingIso_naturality (𝟙 U) g
    rw [MonoidalCategory.id_tensorHom] at h
    refine h.trans ?_
    congr 2)

open MonoidalCategory in
/-- On underlying sheaves of abelian groups, extension of scalars along `φ` is the tensor
product with the target ring. -/
@[no_expose] noncomputable def pullbackCompToSheafIso {A B : Sheaf K CommRingCat.{w}}
    (φ : ringCatSheaf A ⟶
      ((𝟭 D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf B))
    [(SheafOfModules.pushforward.{w, w, w, w, w, w} φ).IsRightAdjoint] :
    SheafOfModules.pullback.{w, w, w, w, w, w} (F := 𝟭 D) (J := K) (K := K) φ ⋙
        SheafOfModules.toSheaf.{w} (ringCatSheaf B) ≅
      tensorLeft ((SheafOfModules.pushforward.{w, w, w, w, w, w} φ).obj
          (SheafOfModules.unit (ringCatSheaf B))) ⋙
        SheafOfModules.toSheaf.{w} (ringCatSheaf A) := by
  let φ₀ : A.obj ⋙ forget₂ CommRingCat RingCat.{w} ⟶
      (𝟭 D).op ⋙ B.obj ⋙ forget₂ CommRingCat RingCat.{w} := φ.hom
  haveI : (PresheafOfModules.pushforward.{w} φ.hom).IsRightAdjoint :=
    (ScalarExtensionPresheaf.adj φ₀).isRightAdjoint
  let e₁ : PresheafOfModules.pullback.{w} φ.hom ≅ ScalarExtensionPresheaf.ext φ₀ :=
    Adjunction.leftAdjointUniq (PresheafOfModules.pullbackPushforwardAdjunction.{w} φ.hom)
      (ScalarExtensionPresheaf.adj φ₀)
  let sB := PresheafOfModules.sheafificationCompToSheaf.{w} (𝟙 (ringCatSheaf B).obj)
  let sA := PresheafOfModules.sheafificationCompToSheaf.{w} (𝟙 (ringCatSheaf A).obj)
  let a := presheafToSheaf K AddCommGrpCat.{w}
  let f := SheafOfModules.forget (ringCatSheaf A)
  let p := PresheafOfModules.pullback.{w} φ.hom
  let sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf B).obj)
  let T₀ := tensorLeft (C := PresheafOfModules.{w} (ringCatSheaf A).obj)
    ((SheafOfModules.pushforward.{w, w, w, w, w, w} φ).obj
      (SheafOfModules.unit (ringCatSheaf B))).val
  let shA := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf A).obj)
  let c : ScalarExtensionPresheaf.ext φ₀ ⋙
      (PresheafOfModules.toPresheaf (ringCatSheaf B).obj ⋙ a) ≅
      T₀ ⋙ (PresheafOfModules.toPresheaf (ringCatSheaf A).obj ⋙ a) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ScalarExtensionPresheaf.extCompToPresheaf φ₀) a ≪≫
      Functor.associator _ _ _
  exact Functor.isoWhiskerRight (SheafOfModules.pullbackIso φ) _ ≪≫
    Functor.associator f (p ⋙ sh) _ ≪≫
    Functor.isoWhiskerLeft f (Functor.associator p sh _) ≪≫
    Functor.isoWhiskerLeft f (Functor.isoWhiskerLeft p sB) ≪≫
    Functor.isoWhiskerLeft f (Functor.isoWhiskerRight e₁ _) ≪≫
    Functor.isoWhiskerLeft f c ≪≫
    Functor.isoWhiskerLeft f (Functor.isoWhiskerLeft T₀ sA.symm) ≪≫
    Functor.isoWhiskerLeft f (Functor.associator T₀ shA _).symm ≪≫
    (Functor.associator f (T₀ ⋙ shA) _).symm ≪≫
    Functor.isoWhiskerRight (tensorLeftIsoSheafification _).symm _

/-- If the target ring sheaf is flat over the source, extension of scalars preserves finite limits. -/
@[blueprint "scalar_extension_left_exact_of_flat"]
theorem scalarExtension_preservesFiniteLimits_of_flat
    {A B : Sheaf K CommRingCat.{w}}
    (ψ : ringCatSheaf A ⟶ ringCatSheaf B)
    [inst : (SheafOfModules.pushforward.{w, w, w, w, w, w}
      (ψ ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf B))).IsRightAdjoint]
    (hFlat : Flat A ((SheafOfModules.pushforward.{w, w, w, w, w, w}
      (ψ ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf B))).obj
        (SheafOfModules.unit (ringCatSheaf B)))) :
    PreservesFiniteLimits (SheafOfModules.pullback.{w, w, w, w, w, w} (F := 𝟭 D) (J := K) (K := K)
      (ψ ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf B))) := by
  have e := pullbackCompToSheafIso
    (ψ ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf B))
  have hT := hFlat.1
  have hS : PreservesFiniteLimits (SheafOfModules.toSheaf.{w} (ringCatSheaf B)) := by
    infer_instance
  have hA : PreservesFiniteLimits (SheafOfModules.toSheaf.{w} (ringCatSheaf A)) := by
    infer_instance
  have h2 := comp_preservesFiniteLimits (MonoidalCategory.tensorLeft
    ((SheafOfModules.pushforward.{w, w, w, w, w, w}
      (ψ ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf B))).obj
        (SheafOfModules.unit (ringCatSheaf B)))) (SheafOfModules.toSheaf.{w} (ringCatSheaf A))
  have h1 := preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (SheafOfModules.toSheaf.{w} (ringCatSheaf B))

end CategoryTheory.Sheaf
