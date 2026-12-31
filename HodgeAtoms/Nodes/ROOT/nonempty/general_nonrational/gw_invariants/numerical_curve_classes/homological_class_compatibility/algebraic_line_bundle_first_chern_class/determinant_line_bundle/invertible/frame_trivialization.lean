module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda

public import TauCeti.LinearAlgebra.ExteriorPower.Determinant
public import TauCeti.LinearAlgebra.ExteriorPower.Square
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace HodgeAtoms

/-- A frame induces a trivialization of the sheafified exterior power, with
its prescribed image of one on every subopen. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible.frame_trivialization"]
theorem determinant_frame_trivialization (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (U : Y.Opens)
    (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ E.over U) :
    let P := (Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E
    let D : Y.Modules := (PresheafOfModules.sheafification (R := Y.ringCatSheaf)
      (𝟙 Y.ringCatSheaf.obj)).obj P
    let η := (PresheafOfModules.sheafificationAdjunction
      (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).unit.app P
    ∃ θ : SheafOfModules.unit (Y.ringCatSheaf.over U) ≅ D.over U,
      ∀ W : Over U,
        θ.hom.val.app (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)) = η.app (.op W.left)
          (exteriorPower.ιMulti (Y.presheaf.obj (.op W.left)) r
            (fun i => e.hom.val.app (.op W)
              ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up i)).val.app (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left))))) := by
  classical
  intro P D η
  have free_sections_basis {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
      [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
      (Rc : Sheaf J CommRingCat.{u}) (I : Type u) [Finite I] (X : Cᵒᵖ) :
      ∃ b : Module.Basis I ((TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj X)
          ((SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf Rc) I).val.obj X),
        ∀ i, b i = (SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf Rc) i).val.app X
          (1 : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj X) := by
    classical
    let F := fun _ : I ↦ MonoidalCategory.tensorUnit (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf Rc))
    let T := (TauCeti.SheafOfModules.biproductIsoFree (R := Rc) I).symm ≪≫ biproduct.isoProduct F
    let c := (SheafOfModules.evaluation (TauCeti.SheafOfModules.ringCatSheaf Rc) X).mapIso T ≪≫
      PreservesProduct.iso (SheafOfModules.evaluation (TauCeti.SheafOfModules.ringCatSheaf Rc) X) F ≪≫
        ModuleCat.piIsoPi (fun i => (SheafOfModules.evaluation (TauCeti.SheafOfModules.ringCatSheaf Rc) X).obj (F i))
    have hp (j : I) : c.hom ≫ ModuleCat.ofHom (LinearMap.proj j) =
        (SheafOfModules.evaluation (TauCeti.SheafOfModules.ringCatSheaf Rc) X).map (T.hom ≫ Pi.π F j) := by
      simp only [c, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
        ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom, piComparison_comp_π,
        Functor.map_comp]
    have h (i j : I) : SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf Rc) i ≫ T.hom ≫ Pi.π F j =
        if i = j then 𝟙 _ else 0 := by
      simp only [T, F, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        TauCeti.SheafOfModules.ιFree_biproductIsoFree_inv_assoc, biproduct.isoProduct_hom]
      erw [limit.lift_π]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Fan.mk_π_app, biproduct.ι_π_self]
        rfl
      · simp only [hij, ↓reduceIte, Fan.mk_π_app, biproduct.ι_π_ne _ hij]
    let c' : (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf Rc) I).val.obj X ≃ₗ[(TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj X]
        (I → (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj X) := c.toLinearEquiv
    refine ⟨Module.Basis.ofEquivFun c', fun i => ?_⟩
    rw [Module.Basis.coe_ofEquivFun]
    apply c'.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    have hj : (c' ((SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf Rc) i).val.app X
        (1 : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj X))) j =
        ((SheafOfModules.evaluation (TauCeti.SheafOfModules.ringCatSheaf Rc) X).map
          (SheafOfModules.ιFree (R := TauCeti.SheafOfModules.ringCatSheaf Rc) i ≫ T.hom ≫ Pi.π F j)).hom
          (1 : (TauCeti.SheafOfModules.ringCatSheaf Rc).obj.obj X) := by
      rw [Functor.map_comp, ← hp]
      rfl
    rw [hj, h]
    split_ifs with hij
    · subst hij
      simp only [Pi.single_eq_same]
      rfl
    · simp [hij]
      rfl
  let R := Y.ringCatSheaf.over U
  let I := ULift.{u} (Fin r)
  let E' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
    (Scheme.Modules.toPresheafOfModules Y).obj E
  -- The frame vectors over each `W`.
  let v (W : Over U) (i : Fin r) : E'.obj (.op W.left) :=
    e.hom.val.app (.op W) ((SheafOfModules.ιFree (R := R) (ULift.up i)).val.app (.op W)
      (1 : Y.ringCatSheaf.obj.obj (.op W.left)))
  have hbasis (W : Over U) : ∃ b : Module.Basis (Fin r) (Y.presheaf.obj (.op W.left))
      (E'.obj (.op W.left)), ∀ i, b i = v W i := by
    obtain ⟨bF, hbF⟩ : ∃ b : Module.Basis I (R.obj.obj (.op W))
        ((SheafOfModules.free (R := R) I).val.obj (.op W)), ∀ i, b i =
          (SheafOfModules.ιFree (R := R) i).val.app (.op W) (1 : R.obj.obj (.op W)) :=
      free_sections_basis (Y.sheaf.over U) I (.op W)
    let eW := (SheafOfModules.evaluation R (.op W)).mapIso e
    let b0 : Module.Basis (Fin r) (R.obj.obj (.op W)) ((E.over U).val.obj (.op W)) :=
      (bF.map eW.toLinearEquiv).reindex Equiv.ulift
    have hb0 (i : Fin r) : b0 i = v W i := by
      have h1 := Module.Basis.reindex_apply (bF.map eW.toLinearEquiv) Equiv.ulift i
      have h2 := Module.Basis.map_apply bF eW.toLinearEquiv (Equiv.ulift.symm i)
      rw [hbF] at h2
      exact h1.trans h2
    exact ⟨b0, hb0⟩
  choose b hb using hbasis
  -- The wedge of the frame, a section of the exterior power over `U`.
  let g (W : Over U) : P.obj (.op W.left) :=
    exteriorPower.ιMulti (Y.presheaf.obj (.op W.left)) r (v W)
  let PU := (PresheafOfModules.pushforward (F := Over.forget U)
    (TauCeti.SheafOfModules.pushforwardRingIso
      (J := (Opens.grothendieckTopology Y).over U)
      (K := Opens.grothendieckTopology Y) (Over.forget U) Y.ringCatSheaf).inv).obj P
  have hg (W V : Over U) (f : V ⟶ W) : PU.map f.op (g W) = g V := by
    have hn (i : Fin r) : E'.map f.left.op (v W i) = v V i := by
      have h := PresheafOfModules.naturality_apply
        (SheafOfModules.ιFree (R := R) (ULift.up i) ≫ e.hom).val f.op
        (1 : R.obj.obj (.op W))
      have h1 : (SheafOfModules.unit R).val.map f.op (1 : R.obj.obj (.op W)) =
          (1 : R.obj.obj (.op V)) :=
        PresheafOfModules.unit_map_one _ _
      rw [h1] at h
      exact h.symm
    change ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r).obj E').map f.left.op
      (ModuleCat.exteriorPower.mk (v W)) = ModuleCat.exteriorPower.mk (v V)
    rw [PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk]
    exact congrArg ModuleCat.exteriorPower.mk (funext hn)
  -- The map from the unit sending one to the wedge of the frame.
  let s : PU.sections :=
    PresheafOfModules.sectionsMk (fun W => g W.unop) (fun W V f => hg W.unop V.unop f.unop)
  let φ : (SheafOfModules.unit R).val ⟶ PU := (PresheafOfModules.unitHomEquiv PU).symm s
  have hφ1 (W : Over U) : φ.app (.op W) (1 : R.obj.obj (.op W)) = g W :=
    congrArg (fun t : PU.sections => t.val (.op W))
      ((PresheafOfModules.unitHomEquiv PU).apply_symm_apply s)
  have hφ (W : Over U) (a : R.obj.obj (.op W)) : φ.app (.op W) a = a • (show PU.obj (.op W) from g W) := by
    calc φ.app (.op W) a = φ.app (.op W) (a • (1 : R.obj.obj (.op W))) := by
          rw [smul_eq_mul, mul_one]
      _ = a • φ.app (.op W) (1 : R.obj.obj (.op W)) := map_smul (φ.app (.op W)).hom a _
      _ = a • (show PU.obj (.op W) from g W) := by rw [hφ1]
  have hbij (W : Over U) : Function.Bijective (φ.app (.op W)) := by
    have hfun : (⇑(φ.app (.op W)) : _ → _) = ⇑((b W).exteriorPowerTopEquiv).symm := by
      funext a
      refine (hφ W a).trans (Eq.trans ?_ (Module.Basis.exteriorPowerTopEquiv_symm_apply (b W) a).symm)
      rw [show (⇑(b W) : Fin r → _) = v W from funext (hb W)]
      rfl
    rw [hfun]
    exact ((b W).exteriorPowerTopEquiv).symm.bijective
  have (W : (Over U)ᵒᵖ) : IsIso (φ.app W) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hbij W.unop)
  let q : (SheafOfModules.unit R).val ≅ PU :=
    PresheafOfModules.isoMk (fun W => asIso (φ.app W)) (fun _ _ f => φ.naturality f)
  have : IsIso φ := (inferInstance : IsIso q.hom)
  -- Sheafify, and compare with the restriction of the sheafified exterior power.
  let K := TauCeti.SheafOfModules.overSheafificationIso Y.ringCatSheaf P U
  let j := TauCeti.SheafOfModules.pushforwardToSheafify
    (J := (Opens.grothendieckTopology Y).over U)
    (K := Opens.grothendieckTopology Y) (Over.forget U) Y.ringCatSheaf P
  have hK : K.inv = (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map j ≫
      (TauCeti.SheafOfModules.sheafificationIso R (D.over U)).hom :=
    TauCeti.SheafOfModules.overSheafificationIso_inv Y.ringCatSheaf P U
  let ψ : SheafOfModules.unit R ⟶ D.over U := ⟨φ ≫ j⟩
  let L := TauCeti.SheafOfModules.sheafificationIso R (SheafOfModules.unit R)
  let Mi := TauCeti.SheafOfModules.sheafificationIso R (D.over U)
  let θ : SheafOfModules.unit R ≅ D.over U :=
    L.symm ≪≫ asIso ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map φ) ≪≫ K.symm
  have hθ : θ.hom = ψ := by
    have e1 : (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map φ ≫
        (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map j =
          (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map ψ.val :=
      ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map_comp φ j).symm
    have N : (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map ψ.val ≫ Mi.hom =
        L.hom ≫ ψ :=
      TauCeti.SheafOfModules.sheafificationIso_hom_naturality ψ
    calc θ.hom = L.inv ≫ (((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map φ ≫
          (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map j) ≫ Mi.hom) := by
          change L.inv ≫ (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map φ ≫ K.inv = _
          rw [hK]
          exact congrArg (L.inv ≫ ·) (Category.assoc _ _ _).symm
      _ = L.inv ≫ (L.hom ≫ ψ) := congrArg (L.inv ≫ ·) ((congrArg (· ≫ Mi.hom) e1).trans N)
      _ = ψ := Iso.inv_hom_id_assoc L ψ
  have hj (W : Over U) (x : P.obj (.op W.left)) : j.app (.op W) x = η.app (.op W.left) x := by
    have h1 := congrArg (fun f => f.app (.op W) x)
      (TauCeti.SheafOfModules.toPresheaf_map_pushforwardToSheafify
        (J := (Opens.grothendieckTopology Y).over U)
        (K := Opens.grothendieckTopology Y) (Over.forget U) Y.ringCatSheaf P)
    have h2 := congrArg (fun f => f.app (.op W.left) x)
      (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
        (J := Opens.grothendieckTopology Y) (𝟙 Y.ringCatSheaf.obj) P)
    exact h1.trans h2.symm
  refine ⟨θ, fun W => ?_⟩
  rw [hθ]
  change j.app (.op W) (φ.app (.op W) (1 : R.obj.obj (.op W))) = _
  rw [hφ1, hj]

end HodgeAtoms
