module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.tensor_analytification_isomorphism.child1
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Basic
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Basic
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Pushforward
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Adjunction
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- For local trivializations `tL`, `tM` of invertible sheaves `L`, `M` on a scheme `X`,
identifying the explicit tensor product `L ⊗ M` with the monoidal tensor product sends the
restricted tensor-trivialization generator on an open `U` to the image under `forget.μ` of the
pure tensor of the restricted `tL`- and `tM`-generators. -/
theorem tensorProduct_trivializationGenerator_map
    (X : Scheme)
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (tL : TauCeti.SheafOfModules.LocalTrivializations L.obj)
    (tM : TauCeti.SheafOfModules.LocalTrivializations M.obj)
    (p : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).I) :
    letI : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
        TauCeti.SheafOfModules.monoidalCategory X.sheaf
    letI : MonoidalCategory (PresheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj) :=
        TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf X.sheaf
    letI : (SheafOfModules.forget
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).LaxMonoidal :=
        TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
    let tLM := TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM
    let r := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement
      tL.coversTop tM.coversTop
    let j := (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I tL tM).mp p
    ∀ (U : X.Opens) (hU : U ≤ tLM.X p)
      (hL : U ≤ tL.X (r.leftIndex j)) (hM : U ≤ tM.X (r.rightIndex j)),
      ((TauCeti.SheafOfModules.tensorProductIso X.sheaf L.obj M.obj).hom ≫
        (L.obj.tensorUnderlyingIso M.obj).inv).val.app (op U)
          ((Scheme.Modules.presheaf
            (TauCeti.SheafOfModules.tensorProduct X.sheaf L.obj M.obj)).map
            (homOfLE hU).op
            (Scheme.Modules.trivializationGenerator
              (TauCeti.SheafOfModules.tensorProduct X.sheaf L.obj M.obj) (tLM.iso p))) =
      (CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        L.obj M.obj).app (op U)
          (L.obj.presheaf.map (homOfLE hL).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (r.leftIndex j))) ⊗ₜ[_]
            M.obj.presheaf.map (homOfLE hM).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (r.rightIndex j)))) := by
  let : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
    TauCeti.SheafOfModules.monoidalCategory X.sheaf
  let : MonoidalCategory (PresheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf X.sheaf
  let : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).LaxMonoidal :=
    TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  intro tLM r j U hU hL hM
  set V := r.X j
  have hUV : U ≤ V := hU
  set iL := r.leftIndex j
  set iM := r.rightIndex j
  set fL : V ⟶ tL.X iL := r.left j
  set fM : V ⟶ tM.X iM := r.right j
  let RV := X.sheaf.over V
  let F1 : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf RV) :=
    SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf RV) PUnit
  let tV : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅
      (TauCeti.SheafOfModules.tensorProduct X.sheaf L.obj M.obj).over V :=
    (TauCeti.SheafOfModules.tensorProductFreePUnitIsoLeft RV F1).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft RV (tL.isoOver iL fL) ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight RV (tM.isoOver iM fM) ≪≫
      (TauCeti.SheafOfModules.overTensorProductIso X.sheaf L.obj M.obj V).symm
  have hgen_eq : ∀ (N : X.Modules) {W : X.Opens}
      (t : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ N.over W)
      (hUW : U ≤ W),
      N.presheaf.map (homOfLE hUW).op (Scheme.Modules.trivializationGenerator N t) =
        ((TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over W)).inv ≫ t.hom).val.app
          (op (Over.mk (homOfLE hUW))) (1 : Γ(X, U)) := by
    intro N W t hUW
    have h1 := Scheme.Modules.trivializationCoordinate_map_trivializationGenerator N t (homOfLE hUW)
    have h2 := congrArg (Scheme.Modules.trivializationCoordinate N t (homOfLE hUW)).symm h1
    rw [LinearEquiv.symm_apply_apply] at h2
    exact h2
  let eL : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf RV) ≅ L.obj.over V :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ tL.isoOver iL fL
  let eM : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf RV) ≅ M.obj.over V :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ tM.isoOver iM fM
  let iU : Over V := Over.mk (homOfLE hUV)
  have h_over : ∀ (N : X.Modules) (t : TauCeti.SheafOfModules.LocalTrivializations N)
      (i : t.I) (f : V ⟶ t.X i) (hUW : U ≤ t.X i),
      ((TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ t.isoOver i f).hom.val.app (op iU)
          (1 : Γ(X, U)) =
        N.presheaf.map (homOfLE hUW).op (Scheme.Modules.trivializationGenerator N (t.iso i)) := by
    intro N t i f hUW
    have hcomp : homOfLE hUV ≫ f = homOfLE hUW := Subsingleton.elim _ _
    rw [hgen_eq N (t.iso i) hUW, ← hcomp]
    have heq : ((TauCeti.SheafOfModules.freePUnitIsoUnit (Sheaf.over X.ringCatSheaf V)).symm ≪≫
        t.isoOver i f).hom =
        (SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) f).inv ≫
          (SheafOfModules.overMap X.ringCatSheaf f).map
            ((TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over (t.X i))).inv ≫
              (t.iso i).hom) ≫
          ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app N).hom := by
      change (TauCeti.SheafOfModules.freePUnitIsoUnit (Sheaf.over X.ringCatSheaf V)).inv ≫
          ((TauCeti.SheafOfModules.freePUnitIsoUnit (Sheaf.over X.ringCatSheaf V)).hom ≫
            (SheafOfModules.overMapUnitIso f).inv ≫
            (SheafOfModules.overMap X.ringCatSheaf f).map
              (TauCeti.SheafOfModules.freePUnitIsoUnit (Sheaf.over X.ringCatSheaf (t.X i))).inv) ≫
          (SheafOfModules.overMap X.ringCatSheaf f).map (t.iso i).hom ≫
          ((SheafOfModules.overFunctorMap X.ringCatSheaf f).app N).hom = _
      rw [← Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Category.assoc, Category.assoc]
    rw [heq]
    rfl
  have heL : eL.hom.val.app (op iU) (1 : Γ(X, U)) =
      L.obj.presheaf.map (homOfLE hL).op (Scheme.Modules.trivializationGenerator L.obj (tL.iso iL)) :=
    h_over L.obj tL iL fL hL
  have heM : eM.hom.val.app (op iU) (1 : Γ(X, U)) =
      M.obj.presheaf.map (homOfLE hM).op (Scheme.Modules.trivializationGenerator M.obj (tM.iso iM)) :=
    h_over M.obj tM iM fM hM
  let : MonoidalCategory (PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf RV).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf RV
  let L₀ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := L.obj
  let M₀ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := M.obj
  let Psh := TauCeti.SheafOfModules.pushforwardModule
    (J := (Opens.grothendieckTopology X).over V)
    (K := Opens.grothendieckTopology X) (Over.forget V) X.sheaf
  let Ssh := PresheafOfModules.sheafification
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf RV).obj)
  let LV : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf RV) := Psh.obj L₀
  let MV : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf RV) := Psh.obj M₀
  let U1 : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf RV).obj :=
    𝟙_ (PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf RV).obj)
  let f₁S : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf RV) ⟶ F1 :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit (TauCeti.SheafOfModules.ringCatSheaf RV)).inv
  let f₁ : U1 ⟶ F1.val := f₁S.val
  let f₂ : F1.val ⟶ LV.val := (tL.isoOver iL fL).hom.val
  let g₂ : F1.val ⟶ MV.val := (tM.isoOver iM fM).hom.val
  let eL' : U1 ⟶ LV.val := eL.hom.val
  let eM' : U1 ⟶ MV.val := eM.hom.val
  let S0 : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf RV) :=
    Psh.obj ((PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).obj
      (L₀.val ⊗ M₀.val))
  let P0 : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf RV).obj :=
    (PresheafOfModules.pushforward₀OfCommRingCat (Over.forget V) X.sheaf.obj).obj
      (L₀.val ⊗ M₀.val)
  let μV : LV.val ⊗ MV.val ⟶ P0 :=
    (Functor.Monoidal.μIso
      (PresheafOfModules.pushforward₀OfCommRingCat (Over.forget V) X.sheaf.obj)
      L₀.val M₀.val).hom
  let ptS : P0 ⟶ S0.val :=
    TauCeti.SheafOfModules.pushforwardToSheafify
      (J := (Opens.grothendieckTopology X).over V) (Over.forget V)
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) (L₀.val ⊗ M₀.val)
  let μpt : LV.val ⊗ MV.val ⟶ S0.val := μV ≫ ptS
  let psi : Ssh.obj P0 ⟶ S0 :=
    (TauCeti.SheafOfModules.pushforwardSheafificationIso
      (J := (Opens.grothendieckTopology X).over V) (Over.forget V)
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) (L₀.val ⊗ M₀.val)).inv
  let shU : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf RV) ⟶ Ssh.obj U1 :=
    (TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf RV)
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf RV))).inv
  let shF : F1 ⟶ Ssh.obj F1.val :=
    (TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf RV) F1).inv
  let shT : Ssh.obj S0.val ⟶ S0 :=
    (TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf RV) S0).hom
  let g_pre : U1 ⟶ S0.val := (λ_ U1).inv ≫ (eL' ⊗ₘ eM') ≫ μpt
  let g_sheaf : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf RV) ⟶ S0 := ⟨g_pre⟩
  have hcomp_sheaf :
      f₁S ≫
        tV.hom ≫
        Psh.map (TauCeti.SheafOfModules.tensorProductIso X.sheaf L₀ M₀).hom =
      g_sheaf := by
    have hmid :
        (λ_ U1).inv ≫
          (U1 ◁ f₁) ≫
          (f₁ ▷ F1.val) ≫
          (f₂ ▷ F1.val) ≫
          (LV.val ◁ g₂) =
        (λ_ U1).inv ≫ (eL' ⊗ₘ eM') := by
      congr 1
      change (U1 ◁ f₁) ≫ (f₁ ▷ F1.val) ≫ (f₂ ▷ F1.val) ≫ (LV.val ◁ g₂) =
        (f₁ ≫ f₂) ⊗ₘ (f₁ ≫ g₂)
      rw [← Category.assoc (f₁ ▷ F1.val), ← MonoidalCategory.comp_whiskerRight,
        ← Category.assoc (U1 ◁ f₁), MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.tensorHom_def]
    have hsh : shU ≫ Ssh.map g_pre ≫ shT = g_sheaf := by
      have hnat : Ssh.map g_pre ≫ shT =
          (TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf RV)
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf RV))).hom ≫ g_sheaf :=
        TauCeti.SheafOfModules.sheafificationIso_hom_naturality g_sheaf
      rw [hnat]
      exact Iso.inv_hom_id_assoc _ _
    have hflat : f₁S ≫ tV.hom ≫ Psh.map (TauCeti.SheafOfModules.tensorProductIso X.sheaf L₀ M₀).hom =
        f₁S ≫ shF ≫ Ssh.map (λ_ F1.val).inv ≫ Ssh.map (f₁ ▷ F1.val) ≫
        Ssh.map (f₂ ▷ F1.val) ≫ Ssh.map (LV.val ◁ g₂) ≫ Ssh.map μV ≫ psi := by
      ext U'
      rfl
    have hnat1 : f₁S ≫ shF = shU ≫ Ssh.map f₁ :=
      TauCeti.SheafOfModules.sheafificationIso_inv_naturality f₁S
    have hpsi : psi = Ssh.map ptS ≫ shT :=
      TauCeti.SheafOfModules.pushforwardSheafificationIso_inv _ _ _
    have hpre :
        f₁ ≫ (λ_ F1.val).inv ≫ (f₁ ▷ F1.val) ≫ (f₂ ▷ F1.val) ≫ (LV.val ◁ g₂) ≫ μV ≫ ptS =
        g_pre := by
      rw [← Category.assoc f₁, leftUnitor_inv_naturality, Category.assoc]
      have h := congrArg (· ≫ μpt) hmid
      simpa only [g_pre, μpt, Category.assoc] using h
    rw [← hsh, hflat, ← Category.assoc f₁S, hnat1, Category.assoc, hpsi]
    simp only [← Ssh.map_comp_assoc]
    exact congrArg (fun x => shU ≫ Ssh.map x ≫ shT) hpre
  have hval := congrArg (fun f => ((L.obj.tensorUnderlyingIso M.obj).inv.val.app (op U))
    (f.val.app (op iU) (1 : Γ(X, U)))) hcomp_sheaf
  have hlhs : ((TauCeti.SheafOfModules.tensorProductIso X.sheaf L.obj M.obj).hom ≫
        (L.obj.tensorUnderlyingIso M.obj).inv).val.app (op U)
          ((Scheme.Modules.presheaf
            (TauCeti.SheafOfModules.tensorProduct X.sheaf L.obj M.obj)).map
            (homOfLE hU).op
            (Scheme.Modules.trivializationGenerator
              (TauCeti.SheafOfModules.tensorProduct X.sheaf L.obj M.obj) (tLM.iso p))) =
      ((L.obj.tensorUnderlyingIso M.obj).inv.val.app (op U))
        (((TauCeti.SheafOfModules.freePUnitIsoUnit (TauCeti.SheafOfModules.ringCatSheaf RV)).inv ≫
          tV.hom ≫
          Psh.map (TauCeti.SheafOfModules.tensorProductIso X.sheaf L.obj M.obj).hom).val.app (op iU)
          (1 : Γ(X, U))) := by
    have h0 := hgen_eq (TauCeti.SheafOfModules.tensorProduct X.sheaf L.obj M.obj) tV hUV
    change ((L.obj.tensorUnderlyingIso M.obj).inv.val.app (op U))
      (((TauCeti.SheafOfModules.tensorProductIso X.sheaf L.obj M.obj).hom.val.app (op U))
        ((Scheme.Modules.presheaf
          (TauCeti.SheafOfModules.tensorProduct X.sheaf L.obj M.obj)).map (homOfLE hUV).op
          (Scheme.Modules.trivializationGenerator
            (TauCeti.SheafOfModules.tensorProduct X.sheaf L.obj M.obj) tV))) = _
    rw [h0]
    rfl
  rw [hlhs, hval]
  have hlam : ((λ_ U1).inv.app (op iU)) (1 : Γ(X, U)) =
      (1 : Γ(X, U)) ⊗ₜ[Γ(X, U)] (1 : Γ(X, U)) := by
    rfl
  have hfg := congrArg (fun f => f.app (op U)
    (L.obj.presheaf.map (homOfLE hL).op (Scheme.Modules.trivializationGenerator L.obj (tL.iso iL)) ⊗ₜ[X.sheaf.obj.obj (op U)]
     M.obj.presheaf.map (homOfLE hM).op (Scheme.Modules.trivializationGenerator M.obj (tM.iso iM))))
    (TauCeti.SheafOfModules.forget_μ X.sheaf L.obj M.obj)
  rw [hfg]
  change ((L.obj.tensorUnderlyingIso M.obj).inv.val.app (op U))
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app (L.obj.val ⊗ M.obj.val)).app (op U)
      (((Functor.Monoidal.μIso
        (PresheafOfModules.pushforward₀OfCommRingCat (Over.forget V) X.sheaf.obj)
        L.obj.val M.obj.val).hom.app (op iU))
        (((eL' ⊗ₘ eM').app (op iU))
          (((λ_ U1).inv.app (op iU)) (1 : Γ(X, U)))))) = _
  rw [hlam]
  change ((L.obj.tensorUnderlyingIso M.obj).inv.val.app (op U))
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app (L.obj.val ⊗ M.obj.val)).app (op U)
      (eL.hom.val.app (op iU) (1 : Γ(X, U)) ⊗ₜ[X.sheaf.obj.obj (op U)]
        eM.hom.val.app (op iU) (1 : Γ(X, U)))) = _
  rw [heL, heM]
  rfl

open scoped Manifold ContDiff

-- The statement elaborates in about 8 s; with asynchronous elaboration the default budget runs out.
set_option maxHeartbeats 1000000 in
/-- Combined tensor-analytification statement. Write `φ^*` for pullback along the
pointwise-evaluation morphism `φ`. There is an isomorphism family
`E L M : φ^*(L ⊗ M) ≅ φ^*L ⊗ φ^*M` (tensors are the explicit
`TauCeti.SheafOfModules.tensorProduct`, over `Y.left.sheaf` and over the holomorphic-function
sheaf) which is the canonical comparison: its forward map is the oplax tensor map `δ` of the
pullback functor (the mate of the tensor map of pushforward), read through the identifications
`TauCeti.SheafOfModules.tensorProductIso` and `SheafOfModules.tensorUnderlyingIso` of the
explicit tensor product with the monoidal one; in particular this canonical map is invertible.
Moreover:
1. `E` is natural in each factor for isomorphisms of invertible sheaves, via the
   tensor-product congruence isomorphisms;
2. `E` is compatible with the tensor-product symmetry;
3. frame action: for local trivializations `tL`, `tM` and their tensor trivialization `tLM`,
   the adjunction transpose of `E` sends the (restricted) `tLM`-frame generator to the tensor of
   the pulled-back `tL`- and `tM`-frame generators on the corresponding refinement index;
4. transition functions: if `g`, `h` are the transition units of the frames of `L`, `M`
   (`hg`, `hh`: the unit sends the `i'`-generator to the `i`-generator, resp. `j'` to `j`), and
   `tLM = tensorProduct tL tM` (`htLM`) with refinement indices `li`, `ri` (`hli`, `hri`), then
   the frame-change coordinate of `tLM` from `p` to `q` evaluates at every complex point to the
   product of the evaluations of `g (li p) (li q)` and `h (ri p) (ri q)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.tensor_analytification_isomorphism.comb"]
theorem tensorAnalytificationIsomorphismComb
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (hprojective : «def.projective_variety» Y.left Y.hom)
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ =
          Point.evaluate U s (Point.map (𝟙 Y) z))
    [hAdj : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [hSheafAdj : (SheafOfModules.pushforward φ).IsRightAdjoint] :
    let F := SheafOfModules.pullback φ
    haveI : HasWeakSheafify (Opens.grothendieckTopology Y.left) AddCommGrpCat := inferInstance
    haveI : (Opens.grothendieckTopology Y.left).WEqualsLocallyBijective AddCommGrpCat :=
      inferInstance
    haveI : HasWeakSheafify (Opens.grothendieckTopology (ComplexPoint Y)) AddCommGrpCat :=
      inferInstance
    haveI : (Opens.grothendieckTopology (ComplexPoint Y)).WEqualsLocallyBijective AddCommGrpCat :=
      inferInstance
    ∃ E : ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left),
        F.obj (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj) ≅
          TauCeti.SheafOfModules.tensorProduct
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
            (F.obj L.obj) (F.obj M.obj),
      (
        letI : MonoidalCategory (SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)) :=
            TauCeti.SheafOfModules.monoidalCategory Y.left.sheaf
        letI : MonoidalCategory (SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))) :=
            TauCeti.SheafOfModules.monoidalCategory
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        letI : MonoidalCategory (PresheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj) :=
            TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf Y.left.sheaf
        letI : MonoidalCategory (PresheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj) :=
            TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        letI : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))).LaxMonoidal :=
            TauCeti.SheafOfModules.forgetLaxMonoidal
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        letI : F.OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal φ
      ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left),
        (E L M).hom =
          F.map ((TauCeti.SheafOfModules.tensorProductIso Y.left.sheaf L.obj M.obj).hom ≫
              (L.obj.tensorUnderlyingIso M.obj).inv) ≫
            CategoryTheory.Functor.OplaxMonoidal.δ F L.obj M.obj ≫
            ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
            (TauCeti.SheafOfModules.tensorProductIso
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
              (F.obj L.obj) (F.obj M.obj)).inv) ∧
      (∀ (L L' M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
        (e : L.obj ≅ L'.obj),
        (SheafOfModules.pullback φ).map
            (TauCeti.SheafOfModules.tensorProductCongrLeft Y.left.sheaf e).hom ≫
          (E L' M).hom =
          (E L M).hom ≫
            (TauCeti.SheafOfModules.tensorProductCongrLeft
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
              ((SheafOfModules.pullback φ).mapIso e)).hom) ∧
      (∀ (L M M' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
        (e : M.obj ≅ M'.obj),
        (SheafOfModules.pullback φ).map
            (TauCeti.SheafOfModules.tensorProductCongrRight Y.left.sheaf e).hom ≫
          (E L M').hom =
          (E L M).hom ≫
            (TauCeti.SheafOfModules.tensorProductCongrRight
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
              ((SheafOfModules.pullback φ).mapIso e)).hom) ∧
      (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left),
        (SheafOfModules.pullback φ).map
            (TauCeti.SheafOfModules.tensorProductComm Y.left.sheaf L.obj M.obj).hom ≫
          (E M L).hom =
          (E L M).hom ≫
            (TauCeti.SheafOfModules.tensorProductComm
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
              ((SheafOfModules.pullback φ).obj L.obj)
              ((SheafOfModules.pullback φ).obj M.obj)).hom) ∧
      (
        letI : MonoidalCategory (SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)) :=
            TauCeti.SheafOfModules.monoidalCategory Y.left.sheaf
        letI : MonoidalCategory (SheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))) :=
            TauCeti.SheafOfModules.monoidalCategory
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        letI : MonoidalCategory (PresheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj) :=
            TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf Y.left.sheaf
        letI : MonoidalCategory (PresheafOfModules
          (TauCeti.SheafOfModules.ringCatSheaf
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj) :=
            TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        letI : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))).LaxMonoidal :=
            TauCeti.SheafOfModules.forgetLaxMonoidal
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        letI : F.OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal φ
      ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
        (tL : TauCeti.SheafOfModules.LocalTrivializations L.obj)
        (tM : TauCeti.SheafOfModules.LocalTrivializations M.obj)
        (p : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).I),
        let tLM := TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM
        let r := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement
          tL.coversTop tM.coversTop
        let j := (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I tL tM).mp p
        ∀ (U : Y.left.Opens) (hU : U ≤ tLM.X p)
          (hL : U ≤ tL.X (r.leftIndex j)) (hM : U ≤ tM.X (r.rightIndex j)),
          ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app
              (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj) ≫
            (SheafOfModules.pushforward φ).map (E L M).hom).val.app (op U)
              ((Scheme.Modules.presheaf
                (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj)).map
                (homOfLE hU).op
                (Scheme.Modules.trivializationGenerator
                  (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj) (tLM.iso p))) =
          (((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
              (TauCeti.SheafOfModules.tensorProductIso
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
                (F.obj L.obj) (F.obj M.obj)).inv).val.app (op ((Opens.map a).obj U))
            ((CategoryTheory.Functor.LaxMonoidal.μ
              (SheafOfModules.forget
                (TauCeti.SheafOfModules.ringCatSheaf
                  (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
              (F.obj L.obj) (F.obj M.obj)).app (op ((Opens.map a).obj U))
                (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L.obj).val.app (op U)
                  (L.obj.presheaf.map (homOfLE hL).op
                    (Scheme.Modules.trivializationGenerator L.obj (tL.iso (r.leftIndex j)))) ⊗ₜ[_]
                ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M.obj).val.app (op U)
                  (M.obj.presheaf.map (homOfLE hM).op
                    (Scheme.Modules.trivializationGenerator M.obj
                      (tM.iso (r.rightIndex j))))))) ∧
      ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
        (tL : TauCeti.SheafOfModules.LocalTrivializations L.obj)
        (tM : TauCeti.SheafOfModules.LocalTrivializations M.obj)
        (tLM : TauCeti.SheafOfModules.LocalTrivializations
          (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj))
        (htLM : tLM = TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM)
        (li : tLM.I → tL.I) (ri : tLM.I → tM.I)
        (hli : ∀ p, li p = (CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement
          tL.coversTop tM.coversTop).leftIndex
          ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I tL tM).mp
            (Eq.mp (congrArg TauCeti.SheafOfModules.LocalTrivializations.I htLM) p)))
        (hri : ∀ p, ri p = (CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement
          tL.coversTop tM.coversTop).rightIndex
          ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I tL tM).mp
            (Eq.mp (congrArg TauCeti.SheafOfModules.LocalTrivializations.I htLM) p)))
        (g : ∀ i i' : tL.I, Γ(Y.left, tL.X i ⊓ tL.X i')ˣ)
        (h : ∀ j j' : tM.I, Γ(Y.left, tM.X j ⊓ tM.X j')ˣ)
        (hg : ∀ i i',
          L.obj.presheaf.map (infLELeft (tL.X i) (tL.X i')).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso i)) =
            (g i i' : Γ(Y.left, tL.X i ⊓ tL.X i')) •
              L.obj.presheaf.map (infLERight (tL.X i) (tL.X i')).op
                (Scheme.Modules.trivializationGenerator L.obj (tL.iso i')))
        (hh : ∀ j j',
          M.obj.presheaf.map (infLELeft (tM.X j) (tM.X j')).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso j)) =
            (h j j' : Γ(Y.left, tM.X j ⊓ tM.X j')) •
              M.obj.presheaf.map (infLERight (tM.X j) (tM.X j')).op
                (Scheme.Modules.trivializationGenerator M.obj (tM.iso j'))),
        ∀ (p q : tLM.I) (z : ComplexPoint Y)
          (hz : z ∈ Point.overOpen (tLM.X p ⊓ tLM.X q)),
          Point.evaluate (tLM.X p ⊓ tLM.X q)
            (Scheme.Modules.trivializationCoordinate
              (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj) (tLM.iso q)
              (infLERight (tLM.X p) (tLM.X q))
              ((Scheme.Modules.presheaf
                (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj)).map
                (infLELeft (tLM.X p) (tLM.X q)).op
                (Scheme.Modules.trivializationGenerator
                  (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj)
                  (tLM.iso p))))
            z =
            Point.evaluate (tL.X (li p) ⊓ tL.X (li q)) (g (li p) (li q)) z *
            Point.evaluate (tM.X (ri p) ⊓ tM.X (ri q)) (h (ri p) (ri q)) z := by
  intro F
  let : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)) :=
    TauCeti.SheafOfModules.monoidalCategory Y.left.sheaf
  let : SymmetricCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)) :=
    TauCeti.SheafOfModules.symmetricCategory Y.left.sheaf
  let : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))) :=
    TauCeti.SheafOfModules.monoidalCategory
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  let : SymmetricCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))) :=
    TauCeti.SheafOfModules.symmetricCategory
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  let : MonoidalCategory (PresheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf Y.left.sheaf
  let : SymmetricCategory (PresheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj) :=
    TauCeti.SheafOfModules.instSymmetricPresheafOfModulesRingCatSheaf Y.left.sheaf
  let : MonoidalCategory (PresheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  let : SymmetricCategory (PresheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj) :=
    TauCeti.SheafOfModules.instSymmetricPresheafOfModulesRingCatSheaf
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  let : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)).LaxMonoidal :=
    TauCeti.SheafOfModules.forgetLaxMonoidal Y.left.sheaf
  let : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))).LaxMonoidal :=
    TauCeti.SheafOfModules.forgetLaxMonoidal
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
  let : (SheafOfModules.pushforward φ).LaxMonoidal :=
    SheafOfModules.pushforwardLaxMonoidal φ
  let : F.OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal φ
  have hδIso : ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left),
      IsIso (CategoryTheory.Functor.OplaxMonoidal.δ F L.obj M.obj) :=
    tensorAnalytificationComparisonIsIso Y d a ha φ hφ
  have hgen := tensorProduct_trivializationGenerator_map Y.left
  let E : ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left),
      F.obj (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj) ≅
        TauCeti.SheafOfModules.tensorProduct
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L.obj) (F.obj M.obj) := fun L M =>
    have := hδIso L M
    F.mapIso ((TauCeti.SheafOfModules.tensorProductIso Y.left.sheaf L.obj M.obj) ≪≫
        (L.obj.tensorUnderlyingIso M.obj).symm) ≪≫
      asIso (CategoryTheory.Functor.OplaxMonoidal.δ F L.obj M.obj) ≪≫
      ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)) ≪≫
      (TauCeti.SheafOfModules.tensorProductIso
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        (F.obj L.obj) (F.obj M.obj)).symm
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L M
    simp [E, Category.assoc]
  · intro L L' M e
    change F.map (TauCeti.SheafOfModules.tensorProductCongrLeft Y.left.sheaf e).hom ≫ (E L' M).hom =
      (E L M).hom ≫ (TauCeti.SheafOfModules.tensorProductCongrLeft
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        (F.mapIso e)).hom
    simp only [E, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc]
    have hL := TauCeti.SheafOfModules.tensorProductCongrLeft_hom_comp_tensorProductIso_hom_comp_tensorUnderlyingIso_inv
      (R := Y.left.sheaf) (N := M.obj) e
    erw [hL]
    simp only [Functor.map_comp, Category.assoc]
    have hδL := CategoryTheory.Functor.OplaxMonoidal.δ_natural_left_assoc F e.hom M.obj
      (h := ((F.obj L'.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L'.obj) (F.obj M.obj)).inv)
    erw [← hδL]
    have hR := TauCeti.SheafOfModules.tensorProductCongrLeft_hom_comp_tensorProductIso_hom_comp_tensorUnderlyingIso_inv
      (R := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
      (N := F.obj M.obj) (F.mapIso e)
    have hR' : (F.map e.hom ▷ F.obj M.obj) ≫
        ((F.obj L'.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L'.obj) (F.obj M.obj)).inv =
        ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L.obj) (F.obj M.obj)).inv ≫
        (TauCeti.SheafOfModules.tensorProductCongrLeft
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.mapIso e)).hom := by
      rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, ← Iso.eq_comp_inv]
      have key := congrArg (fun x =>
          ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
            (TauCeti.SheafOfModules.tensorProductIso
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
              (F.obj L.obj) (F.obj M.obj)).inv ≫ x)
        hR.symm
      rw [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] at key
      exact key
    rw [hR']
  · intro L M M' e
    change F.map (TauCeti.SheafOfModules.tensorProductCongrRight Y.left.sheaf e).hom ≫ (E L M').hom =
      (E L M).hom ≫ (TauCeti.SheafOfModules.tensorProductCongrRight
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        (F.mapIso e)).hom
    simp only [E, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc]
    have hL := TauCeti.SheafOfModules.tensorProductCongrRight_hom_comp_tensorProductIso_hom_comp_tensorUnderlyingIso_inv
      (R := Y.left.sheaf) (M := L.obj) e
    erw [hL]
    simp only [Functor.map_comp, Category.assoc]
    have hδR := CategoryTheory.Functor.OplaxMonoidal.δ_natural_right_assoc F L.obj e.hom
      (h := ((F.obj L.obj).tensorUnderlyingIso (F.obj M'.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L.obj) (F.obj M'.obj)).inv)
    erw [← hδR]
    have hR := TauCeti.SheafOfModules.tensorProductCongrRight_hom_comp_tensorProductIso_hom_comp_tensorUnderlyingIso_inv
      (R := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
      (M := F.obj L.obj) (F.mapIso e)
    have hR' : (F.obj L.obj ◁ F.map e.hom) ≫
        ((F.obj L.obj).tensorUnderlyingIso (F.obj M'.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L.obj) (F.obj M'.obj)).inv =
        ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L.obj) (F.obj M.obj)).inv ≫
        (TauCeti.SheafOfModules.tensorProductCongrRight
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.mapIso e)).hom := by
      rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, ← Iso.eq_comp_inv]
      have key := congrArg (fun x =>
          ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
            (TauCeti.SheafOfModules.tensorProductIso
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
              (F.obj L.obj) (F.obj M.obj)).inv ≫ x)
        hR.symm
      rw [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] at key
      exact key
    rw [hR']
  · intro L M
    change F.map (TauCeti.SheafOfModules.tensorProductComm Y.left.sheaf L.obj M.obj).hom ≫ (E M L).hom =
      (E L M).hom ≫ (TauCeti.SheafOfModules.tensorProductComm
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        (F.obj L.obj) (F.obj M.obj)).hom
    simp only [E, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
    have hL : (TauCeti.SheafOfModules.tensorProductComm Y.left.sheaf L.obj M.obj).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso Y.left.sheaf M.obj L.obj).hom ≫
        (M.obj.tensorUnderlyingIso L.obj).inv =
        (TauCeti.SheafOfModules.tensorProductIso Y.left.sheaf L.obj M.obj).hom ≫
        (L.obj.tensorUnderlyingIso M.obj).inv ≫ (β_ L.obj M.obj).hom := by
      let L₀ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) := L.obj
      let M₀ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) := M.obj
      change (𝟙 _ ≫ (PresheafOfModules.sheafification
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj)).map (β_ L₀.val M₀.val).hom ≫
          𝟙 _) ≫ 𝟙 _ ≫ (M₀.tensorUnderlyingIso L₀).inv =
        𝟙 _ ≫ (L₀.tensorUnderlyingIso M₀).inv ≫ (β_ L₀ M₀).hom
      simp only [Category.id_comp, Category.comp_id]
      rw [Iso.comp_inv_eq, Category.assoc]
      have hB := SheafOfModules.braiding_hom_tensorUnderlyingIso_hom (R := Y.left.sheaf) L₀ M₀
      rw [hB, Iso.inv_hom_id_assoc]
    have hR : (β_ (F.obj L.obj) (F.obj M.obj)).hom ≫
        ((F.obj M.obj).tensorUnderlyingIso (F.obj L.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj M.obj) (F.obj L.obj)).inv =
        ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L.obj) (F.obj M.obj)).inv ≫
        (TauCeti.SheafOfModules.tensorProductComm
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj L.obj) (F.obj M.obj)).hom := by
      change (β_ (F.obj L.obj) (F.obj M.obj)).hom ≫
          ((F.obj M.obj).tensorUnderlyingIso (F.obj L.obj)).hom ≫ 𝟙 _ =
        ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫ 𝟙 _ ≫
          (𝟙 _ ≫ (PresheafOfModules.sheafification _).map
            (β_ (F.obj L.obj).val (F.obj M.obj).val).hom ≫ 𝟙 _)
      simp only [Category.id_comp, Category.comp_id]
      exact SheafOfModules.braiding_hom_tensorUnderlyingIso_hom
        (R := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        (F.obj L.obj) (F.obj M.obj)
    rw [← Functor.map_comp_assoc]
    rw [hL]
    rw [F.map_comp_assoc, F.map_comp_assoc]
    have hFm := F.map_comp (L.obj.tensorUnderlyingIso M.obj).inv (β_ L.obj M.obj).hom
    erw [hFm, Category.assoc]
    have hβ := SheafOfModules.pullback_map_braiding_hom_comp_δ_assoc φ L.obj M.obj
      (h := ((F.obj M.obj).tensorUnderlyingIso (F.obj L.obj)).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
          (F.obj M.obj) (F.obj L.obj)).inv)
    erw [hβ]
    rw [hR]
  · intro L M tL tM p tLM r j U hU hL hM
    let ψ_LM := (TauCeti.SheafOfModules.tensorProductIso Y.left.sheaf L.obj M.obj).hom ≫
      (L.obj.tensorUnderlyingIso M.obj).inv
    let ψ_T := ((F.obj L.obj).tensorUnderlyingIso (F.obj M.obj)).hom ≫
      (TauCeti.SheafOfModules.tensorProductIso
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
        (F.obj L.obj) (F.obj M.obj)).inv
    have hE_hom : (E L M).hom = F.map ψ_LM ≫ CategoryTheory.Functor.OplaxMonoidal.δ F L.obj M.obj ≫ ψ_T := by
      simp [E, ψ_LM, ψ_T, Category.assoc]
    have h_adj : (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app
          (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj) ≫
        (SheafOfModules.pushforward φ).map (E L M).hom =
        ψ_LM ≫
        ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L.obj ⊗ₘ
          (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M.obj) ≫
        CategoryTheory.Functor.LaxMonoidal.μ (SheafOfModules.pushforward φ)
          (F.obj L.obj) (F.obj M.obj) ≫
        (SheafOfModules.pushforward φ).map ψ_T := by
      rw [hE_hom, (SheafOfModules.pushforward φ).map_comp, (SheafOfModules.pushforward φ).map_comp]
      rw [← Category.assoc]
      have hnat_u := ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.naturality ψ_LM).symm
      change (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app
          (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj) ≫
          (SheafOfModules.pushforward φ).map (F.map ψ_LM) =
        ψ_LM ≫ (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app (L.obj ⊗ M.obj) at hnat_u
      rw [hnat_u, Category.assoc,
        ← Category.assoc ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app (L.obj ⊗ M.obj))]
      have hδ : (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app (L.obj ⊗ M.obj) ≫
          (SheafOfModules.pushforward φ).map (CategoryTheory.Functor.OplaxMonoidal.δ F L.obj M.obj) =
          ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L.obj ⊗ₘ
            (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M.obj) ≫
          CategoryTheory.Functor.LaxMonoidal.μ (SheafOfModules.pushforward φ)
            (F.obj L.obj) (F.obj M.obj) := by
        have h1 := ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv (L.obj ⊗ M.obj)
          (F.obj L.obj ⊗ F.obj M.obj)).apply_symm_apply
            (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L.obj ⊗ₘ
              (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M.obj) ≫
            CategoryTheory.Functor.LaxMonoidal.μ (SheafOfModules.pushforward φ)
              (F.obj L.obj) (F.obj M.obj))
        have h2 : ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv (L.obj ⊗ M.obj)
            (F.obj L.obj ⊗ F.obj M.obj)) (CategoryTheory.Functor.OplaxMonoidal.δ F L.obj M.obj) =
            ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L.obj ⊗ₘ
              (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M.obj) ≫
            CategoryTheory.Functor.LaxMonoidal.μ (SheafOfModules.pushforward φ)
              (F.obj L.obj) (F.obj M.obj) :=
          (congrArg ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv (L.obj ⊗ M.obj)
            (F.obj L.obj ⊗ F.obj M.obj)) (SheafOfModules.pullback_δ φ L.obj M.obj)).trans h1
        exact ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv_unit _ _ _).symm.trans h2
      rw [hδ]
      simp only [ψ_LM, Category.assoc]
    rw [h_adj]
    set sL := L.obj.presheaf.map (homOfLE hL).op
      (Scheme.Modules.trivializationGenerator L.obj (tL.iso (r.leftIndex j)))
    set sM := M.obj.presheaf.map (homOfLE hM).op
      (Scheme.Modules.trivializationGenerator M.obj (tM.iso (r.rightIndex j)))
    set sLM := (Scheme.Modules.presheaf
      (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj)).map (homOfLE hU).op
      (Scheme.Modules.trivializationGenerator
        (TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj) (tLM.iso p))
    have h1 := hgen L M tL tM p U hU hL hM
    have hnat := congrArg (fun f => f.app (op U) (sL ⊗ₜ[Y.left.sheaf.obj.obj (op U)] sM))
      (CategoryTheory.Functor.LaxMonoidal.μ_natural
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf))
        ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L.obj)
        ((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M.obj))
    have hμ := SheafOfModules.pushforward_μ_app_tmul φ (F.obj L.obj) (F.obj M.obj) (op U)
      (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L.obj).val.app (op U) sL)
      (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M.obj).val.app (op U) sM)
    change ψ_T.val.app (op ((Opens.map a).obj U))
      ((CategoryTheory.Functor.LaxMonoidal.μ (SheafOfModules.pushforward φ)
        (F.obj L.obj) (F.obj M.obj)).val.app (op U)
        (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L.obj ⊗ₘ
          (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M.obj).val.app (op U)
          (ψ_LM.val.app (op U) sLM))) = _
    rw [h1]
    exact congrArg (ψ_T.val.app (op ((Opens.map a).obj U)))
      ((congrArg ((CategoryTheory.Functor.LaxMonoidal.μ (SheafOfModules.pushforward φ)
        (F.obj L.obj) (F.obj M.obj)).val.app (op U)) hnat.symm).trans hμ)
  · intro L M tL tM tLM htLM li ri hli hri g h hg hh p q z hz
    subst htLM
    let r := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement
      tL.coversTop tM.coversTop
    let jp := (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I tL tM).mp p
    let jq := (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_I tL tM).mp q
    have hlip : li p = r.leftIndex jp := hli p
    have hliq : li q = r.leftIndex jq := hli q
    have hrip : ri p = r.rightIndex jp := hri p
    have hriq : ri q = r.rightIndex jq := hri q
    have hXp : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p = r.X jp :=
      congrFun (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_X tL tM) p
    have hXq : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q = r.X jq :=
      congrFun (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct_X tL tM) q
    have hpW : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q ≤
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p := inf_le_left
    have hqW : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q ≤
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q := inf_le_right
    have hpL : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q ≤
        tL.X (r.leftIndex jp) := hpW.trans (hXp ▸ leOfHom (r.left jp))
    have hqL : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q ≤
        tL.X (r.leftIndex jq) := hqW.trans (hXq ▸ leOfHom (r.left jq))
    have hpM : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q ≤
        tM.X (r.rightIndex jp) := hpW.trans (hXp ▸ leOfHom (r.right jp))
    have hqM : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q ≤
        tM.X (r.rightIndex jq) := hqW.trans (hXq ▸ leOfHom (r.right jq))
    have hWL : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q ≤
        tL.X (r.leftIndex jp) ⊓ tL.X (r.leftIndex jq) := le_inf hpL hqL
    have hWM : (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
        (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q ≤
        tM.X (r.rightIndex jp) ⊓ tM.X (r.rightIndex jq) := le_inf hpM hqM
    let ψ_LM : TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj ≅ L.obj ⊗ M.obj :=
      TauCeti.SheafOfModules.tensorProductIso Y.left.sheaf L.obj M.obj ≪≫
        (L.obj.tensorUnderlyingIso M.obj).symm
    let W := (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p ⊓
      (TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q
    set sLp := L.obj.presheaf.map (homOfLE hpL).op
      (Scheme.Modules.trivializationGenerator L.obj (tL.iso (r.leftIndex jp)))
    set sLq := L.obj.presheaf.map (homOfLE hqL).op
      (Scheme.Modules.trivializationGenerator L.obj (tL.iso (r.leftIndex jq)))
    set sMp := M.obj.presheaf.map (homOfLE hpM).op
      (Scheme.Modules.trivializationGenerator M.obj (tM.iso (r.rightIndex jp)))
    set sMq := M.obj.presheaf.map (homOfLE hqM).op
      (Scheme.Modules.trivializationGenerator M.obj (tM.iso (r.rightIndex jq)))
    set gW : Γ(Y.left, W) := Y.left.presheaf.map (homOfLE hWL).op
      (g (r.leftIndex jp) (r.leftIndex jq) : Γ(Y.left, tL.X (r.leftIndex jp) ⊓ tL.X (r.leftIndex jq)))
    set hW : Γ(Y.left, W) := Y.left.presheaf.map (homOfLE hWM).op
      (h (r.rightIndex jp) (r.rightIndex jq) : Γ(Y.left, tM.X (r.rightIndex jp) ⊓ tM.X (r.rightIndex jq)))
    have hsL : sLp = gW • sLq := by
      have h1 := congrArg (L.obj.presheaf.map (homOfLE hWL).op)
        (hg (r.leftIndex jp) (r.leftIndex jq))
      have hmap : L.obj.presheaf.map (homOfLE hWL).op
          ((g (r.leftIndex jp) (r.leftIndex jq) :
            Γ(Y.left, tL.X (r.leftIndex jp) ⊓ tL.X (r.leftIndex jq))) •
            L.obj.presheaf.map (infLERight (tL.X (r.leftIndex jp)) (tL.X (r.leftIndex jq))).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (r.leftIndex jq)))) =
          gW • L.obj.presheaf.map (homOfLE hWL).op
            (L.obj.presheaf.map (infLERight (tL.X (r.leftIndex jp)) (tL.X (r.leftIndex jq))).op
              (Scheme.Modules.trivializationGenerator L.obj (tL.iso (r.leftIndex jq)))) :=
        L.obj.val.map_smul (homOfLE hWL).op _ _
      rw [hmap] at h1
      have hcompL : homOfLE hWL ≫ infLELeft (tL.X (r.leftIndex jp)) (tL.X (r.leftIndex jq)) =
          homOfLE hpL := Subsingleton.elim _ _
      have hcompR : homOfLE hWL ≫ infLERight (tL.X (r.leftIndex jp)) (tL.X (r.leftIndex jq)) =
          homOfLE hqL := Subsingleton.elim _ _
      simpa only [sLp, sLq, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        hcompL, hcompR] using h1
    have hsM : sMp = hW • sMq := by
      have h1 := congrArg (M.obj.presheaf.map (homOfLE hWM).op)
        (hh (r.rightIndex jp) (r.rightIndex jq))
      have hmap : M.obj.presheaf.map (homOfLE hWM).op
          ((h (r.rightIndex jp) (r.rightIndex jq) :
            Γ(Y.left, tM.X (r.rightIndex jp) ⊓ tM.X (r.rightIndex jq))) •
            M.obj.presheaf.map (infLERight (tM.X (r.rightIndex jp)) (tM.X (r.rightIndex jq))).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (r.rightIndex jq)))) =
          hW • M.obj.presheaf.map (homOfLE hWM).op
            (M.obj.presheaf.map (infLERight (tM.X (r.rightIndex jp)) (tM.X (r.rightIndex jq))).op
              (Scheme.Modules.trivializationGenerator M.obj (tM.iso (r.rightIndex jq)))) :=
        M.obj.val.map_smul (homOfLE hWM).op _ _
      rw [hmap] at h1
      have hcompL : homOfLE hWM ≫ infLELeft (tM.X (r.rightIndex jp)) (tM.X (r.rightIndex jq)) =
          homOfLE hpM := Subsingleton.elim _ _
      have hcompR : homOfLE hWM ≫ infLERight (tM.X (r.rightIndex jp)) (tM.X (r.rightIndex jq)) =
          homOfLE hqM := Subsingleton.elim _ _
      simpa only [sMp, sMq, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        hcompL, hcompR] using h1
    let LM : Y.left.Modules := TauCeti.SheafOfModules.tensorProduct Y.left.sheaf L.obj M.obj
    set sLMp : Γ(LM, W) :=
      LM.presheaf.map
        (infLELeft ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p)
          ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q)).op
        (Scheme.Modules.trivializationGenerator LM
          ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).iso p))
    set sLMq : Γ(LM, W) :=
      LM.presheaf.map
        (infLERight ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p)
          ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q)).op
        (Scheme.Modules.trivializationGenerator LM
          ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).iso q))
    have hsp : ψ_LM.hom.val.app (op W) sLMp =
        (gW * hW) • ψ_LM.hom.val.app (op W) sLMq := by
      have hp' := hgen L M tL tM p W hpW hpL hpM
      have hq' := hgen L M tL tM q W hqW hqL hqM
      change ψ_LM.hom.val.app (op W) sLMp =
        (CategoryTheory.Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf))
          L.obj M.obj).app (op W) (sLp ⊗ₜ[Y.left.sheaf.obj.obj (op W)] sMp) at hp'
      change ψ_LM.hom.val.app (op W) sLMq =
        (CategoryTheory.Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf))
          L.obj M.obj).app (op W) (sLq ⊗ₜ[Y.left.sheaf.obj.obj (op W)] sMq) at hq'
      rw [hp', hq', hsL, hsM]
      let gW' : Y.left.sheaf.obj.obj (op W) := gW
      let hW' : Y.left.sheaf.obj.obj (op W) := hW
      let sLq' : L.obj.val.obj (op W) := sLq
      let sMq' : M.obj.val.obj (op W) := sMq
      have ht : (gW' • sLq') ⊗ₜ[Y.left.sheaf.obj.obj (op W)] (hW' • sMq') =
          (gW' * hW') • (sLq' ⊗ₜ[Y.left.sheaf.obj.obj (op W)] sMq') := by
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
      exact (congrArg ((CategoryTheory.Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf))
        L.obj M.obj).app (op W)) ht).trans
        (((CategoryTheory.Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf))
          L.obj M.obj).app (op W)).hom.map_smul (gW' * hW') _)
    have hsec : sLMp = (gW * hW) • sLMq := by
      have hinv := congrArg (ψ_LM.inv.val.app (op W)) hsp
      have hsmul : ψ_LM.inv.val.app (op W) ((gW * hW) • ψ_LM.hom.val.app (op W) sLMq) =
          (gW * hW) • ψ_LM.inv.val.app (op W) (ψ_LM.hom.val.app (op W) sLMq) :=
        (ψ_LM.inv.val.app (op W)).hom.map_smul (gW * hW) _
      rw [hsmul] at hinv
      have hcancel : ∀ x : Γ(LM, W),
          ψ_LM.inv.val.app (op W) (ψ_LM.hom.val.app (op W) x) = x := fun x =>
        Iso.hom_inv_id_apply
          ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso ψ_LM |>.app (op W)) x
      rw [hcancel sLMp, hcancel sLMq] at hinv
      exact hinv
    have hcoord : Scheme.Modules.trivializationCoordinate LM
        ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).iso q)
        (infLERight ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X p)
          ((TauCeti.SheafOfModules.LocalTrivializations.tensorProduct tL tM).X q)) sLMp = gW * hW := by
      rw [hsec, LinearEquiv.map_smul,
        Scheme.Modules.trivializationCoordinate_map_trivializationGenerator, smul_eq_mul, mul_one]
    rw [hcoord, hlip, hliq, hrip, hriq]
    have heval_mul : Point.evaluate W (gW * hW) z =
        Point.evaluate W gW z * Point.evaluate W hW z := by
      rw [← Point.evaluationHom_apply W ⟨z, hz⟩ (gW * hW),
        ← Point.evaluationHom_apply W ⟨z, hz⟩ gW,
        ← Point.evaluationHom_apply W ⟨z, hz⟩ hW, map_mul]
    rw [heval_mul,
      ← Point.evaluate_res hWL _ z hz,
      ← Point.evaluate_res hWM _ z hz]

end HodgeAtoms
