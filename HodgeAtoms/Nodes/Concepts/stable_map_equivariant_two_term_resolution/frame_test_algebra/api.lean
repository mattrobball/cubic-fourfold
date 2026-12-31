module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_lift_laws.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_independence
import Mathlib.Tactic.Choose

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_coordinates.api
import all HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinates

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

open scoped TensorProduct
local notation "SpecC" => Spec (CommRingCat.of ℂ)

variable {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack SpecC).toSchPseudofunctor ⟶ B}
    {H : Grp (Over SpecC)} {Y : StackInGroupoids.{0}}
    (F : FrameTestSystem z e H (FrameAffineTest.U (X := X)) FrameAffineTest.v)

local notation "base(" V ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U V) (FrameSchemeChart.v V) (FrameSchemeChart.aff V))
local notation "along(" W "," g ")" =>
  (@FrameAffineTest.mk _ (FrameSchemeChart.U W) (Pseudofunctor.StrongTrans.vcomp (FrameSchemeChart.v W) g) (FrameSchemeChart.aff W))

set_option backward.isDefEq.respectTransparency false in
/-- A common Hopf algebra acting in coordinates on all comparison schemes, with the equivariant pullbacks, invariant base functions and regularity in a trivialization. -/
structure FrameTestAlgebra where
  K : CommHopfAlgCat.{0} ℂ
  [alg : ∀ i, Algebra ℂ Γ((F.W i).left, ⊤)]
  θ : ∀ i, Γ((F.W i).left, ⊤) →ₐ[ℂ] K ⊗[ℂ] Γ((F.W i).left, ⊤)
  map : ∀ {i j} (u : F.W i ⟶ F.W j), IsModHom H.X u →
    Γ((F.W j).left, ⊤) →ₐ[ℂ] Γ((F.W i).left, ⊤)
  app : ∀ {i j} (u : F.W i ⟶ F.W j) (h : IsModHom H.X u) x,
    map u h x = u.left.appTop.hom x
  natural : ∀ {i j} (u : F.W i ⟶ F.W j) (h : IsModHom H.X u) x,
    θ i (map u h x) = Algebra.TensorProduct.map (AlgHom.id ℂ K) (map u h) (θ j x)
  invariant : ∀ i x, θ i ((F.π i).left.appTop.hom x) = 1 ⊗ₜ[ℂ] (F.π i).left.appTop.hom x
  regular : ∀ i (w : H.X ⊗ Over.mk (F.b i) ≅ F.W i),
    w.hom ≫ F.π i = snd H.X (Over.mk (F.b i)) →
    @IsModHom _ _ _ _ _ _ H.X _ _ (F.W i) (TauCeti.freeModObj H.X (Over.mk (F.b i))) _ w.hom →
    ∃ (_ : Algebra ℂ Γ(i.U, ⊤)) (b : Γ((F.W i).left, ⊤) ≃ₐ[ℂ] K ⊗[ℂ] Γ(i.U, ⊤)),
      (∀ c : Γ(i.U, ⊤), b ((F.π i).left.appTop.hom c) = 1 ⊗ₜ[ℂ] c) ∧
      ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ K) b.toAlgHom (θ i x) =
        (TensorProduct.assoc ℂ K K Γ(i.U, ⊤)) (Algebra.TensorProduct.map
          (Bialgebra.comulAlgHom ℂ K) (AlgHom.id ℂ _) (b x))



set_option backward.isDefEq.respectTransparency false in
/-- The coordinate coaction of the common automorphism group fixes the base functions on each test and is regular in an equivariant trivialization. -/
theorem frameTestAlgebraExists
    [IsAffineHom H.X.hom] : Nonempty (FrameTestAlgebra F) := by
  have hbase (i : FrameAffineTest X) : IsAffine (Over.mk (F.b i)).left := i.aff
  have := F.aff
  have hw (i : FrameAffineTest X) : IsAffine (F.W i).left := isAffine_of_isAffineHom (F.π i).left
  let alg : ∀ i, Algebra ℂ Γ((F.W i).left, ⊤) := fun i =>
    ((F.W i).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
  obtain ⟨K,θ,hn,hb,hr⟩ := frameTorsorCoordinateAlgebraOverBase H F.W
  choose m hm hc using fun {i j} (u : F.W i ⟶ F.W j) (h : IsModHom H.X u) => hn i j u
  refine ⟨{
    K := K
    alg := alg
    θ := θ
    map := m
    app := fun u h x => DFunLike.congr_fun (hm u h) x
    natural := hc
    invariant := ?_
    regular := ?_ }⟩
  · intro i
    apply hb i (Over.mk (F.b i)) (F.π i)
    let P := H.X ⊗ F.W i
    let t := snd H.X (F.W i) ≫ F.π i
    let x : {x : P ⟶ F.W i // x ≫ F.π i = t} := ⟨snd H.X (F.W i),rfl⟩
    have h := (F.test i).action P t x (fst H.X (F.W i))
    have h' : (fst H.X (F.W i) • snd H.X (F.W i)) ≫ F.π i = t :=
      (congrArg (· ≫ F.π i) h).trans
        (((F.test i).E P t).symm (F.a P (fst H.X (F.W i)) ≪≫ (F.test i).E P t x)).property
    rw [Hom.smul_def,lift_fst_snd,Category.id_comp] at h'
    exact h'
  · intro i w hw he
    exact ⟨((F.b i).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra,
      hr i (Over.mk (F.b i)) (F.π i) w hw he⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison scheme morphism realizing a site arrow is equivariant for the common group. -/
theorem frameSiteLiftEquivariant
    (U V : FrameSchemeChart X) (d : U.obj ⟶ V.obj)
    {f : F.W base(U) ⟶ F.W base(V)} (hf : FrameSiteLift F U V d f) : IsModHom H.X f := by
  obtain ⟨u,_,hm,hu⟩ := frameTestArrowMap F base(U) base(V) d.φ.hom d.iso
  have h : FrameSiteLift F U V d u := by
    unfold FrameSiteLift
    refine frameTestArrowCongr hu rfl ?_
    intro T p
    simp only [EtaleSiteHom.α,Iso.app_hom,Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have he := frameTestArrowUnique hf h
  exact he.symm ▸ hm

variable {F} {M : DifferentialStackModules X}

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the coordinate algebra of all frame tests to the affine étale charts with their atlas module coordinates. -/
def frameChartAlgebraOfTests
    (A : FrameTestAlgebra F) (C : FrameAtlasCoordinates F M) :
    FrameChartAlgebraData ℂ (FrameSchemeChart.obj (X := X)) M where
  H := A.K
  B := fun V => Γ((F.W base(V)).left, ⊤)
  cr := fun _ => inferInstance
  alg := fun V => A.alg base(V)
  θ := fun V => A.θ base(V)
  E := C.E
  scalar := fun V c => (F.π base(V)).left.appTop.hom (C.a V c)
  smul := C.smul
  invariant := fun V c => A.invariant base(V) (C.a V c)
  change := by
    intro U V d
    obtain ⟨f,hf,he⟩ := C.change U V d
    have h := frameSiteLiftEquivariant F U V d hf
    exact ⟨A.map f h,fun x => (he x).trans (A.app f h _).symm,A.natural f h⟩

end HodgeAtoms
