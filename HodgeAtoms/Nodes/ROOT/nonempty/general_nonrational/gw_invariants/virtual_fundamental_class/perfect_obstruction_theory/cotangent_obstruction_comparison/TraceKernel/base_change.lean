module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.map_curry

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The pulled-back Ext class commutes with the comparison of the two paths
around the test square, including the possibly nonflat coefficient change. -/
theorem dmTraceKernel_baseChange_class
    {M T T₁ P P₁ : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (g : StackInGroupoids.Hom T M) (u : StackInGroupoids.Hom T₁ T)
    (t : StackInGroupoids.Hom P T) (t₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (E : Der[M]) (J : DifferentialStackModules T) (i : ℤ)
    (x : dmExtGroup hM hT g E J i) :
    let G := dmStackDerivedPullback g hM hT
    let U := dmStackDerivedPullback u hT hT₁
    let L := dmStackDerivedPullback t hT hP
    let L₁ := dmStackDerivedPullback t₁ hT₁ hP₁
    let F := dmStackDerivedPullback v hP hP₁
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules T) (-i)).obj J
    let a := (dmDerivedPullbackCompIso g u hM hT hT₁).inv.app E
    let b := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism u hT hT₁) (-i) J
    ∀ s : L ⋙ F ≅ U ⋙ L₁,
      (s.hom.app (G.obj E) ≫ L₁.map a) ≫ L₁.map (dmExtBaseChangeMap hM hT hT₁ g u E J i x) =
        F.map (L.map x) ≫ s.hom.app B ≫ L₁.map b := by
  intro G U L L₁ F B a b s
  have h : a ≫ dmExtBaseChangeMap hM hT hT₁ g u E J i x = U.map x ≫ b :=
    (dmDerivedPullbackCompIso g u hM hT hT₁).inv_hom_id_app_assoc E _
  have hn : F.map (L.map x) ≫ s.hom.app B = s.hom.app (G.obj E) ≫ L₁.map (U.map x) :=
    s.hom.naturality x
  rw [Category.assoc, ← L₁.map_comp, h, L₁.map_comp, ← Category.assoc (F.map _), hn,
    Category.assoc]

/-- The affine change of test equation for curried classes follows from
compatibility of coevaluation, the kernel and the tensor comparison. -/
theorem dmTraceKernel_baseChange_of_squares
    {M Y T T₁ P P₁ : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (g : StackInGroupoids.Hom T M) (u : StackInGroupoids.Hom T₁ T)
    (f : StackInGroupoids.Hom P Y) (f₁ : StackInGroupoids.Hom P₁ Y)
    (t : StackInGroupoids.Hom P T) (t₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (ef : Cell(P₁, Y; v.vcomp f, f₁)) (et : Cell(P₁, T; v.vcomp t, t₁.vcomp u))
    (E : Der[M]) (TY : DifferentialStackModules Y) (J : DifferentialStackModules T) (i : ℤ)
    (x : dmExtGroup hM hT g E J i) :
    let G := dmStackDerivedPullback g hM hT
    let G₁ := dmStackDerivedPullback (u.vcomp g) hM hT₁
    let U := dmStackDerivedPullback u hT hT₁
    let L := dmStackDerivedPullback t hT hP
    let L₁ := dmStackDerivedPullback t₁ hT₁ hP₁
    let F := dmStackDerivedPullback v hP hP₁
    let φ := inducedEtaleRingedToposMorphism v hP hP₁
    letI : F.Braided := pullback_symmetric_monoidal _ _ φ
    let J₁ := dmModulePullbackObj hT hT₁ u J
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules T) (-i)).obj J
    let B₁ := (DerivedCategory.singleFunctor (DifferentialStackModules T₁) (-i)).obj J₁
    let Z := dmModulePullbackObj hY hP f TY ⊗ dmModulePullbackObj hT hP t J
    let Z₁ := dmModulePullbackObj hY hP₁ f₁ TY ⊗ dmModulePullbackObj hT₁ hP₁ t₁ J₁
    let S := DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)
    let S₁ := DerivedCategory.singleFunctor (DifferentialStackModules P₁) (-i)
    let a := (dmDerivedPullbackCompIso g u hM hT hT₁).inv.app E
    let b := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism u hT hT₁) (-i) J
    let w := ringedToposSinglePullbackComparison φ (-i) Z ≫
      S₁.map (dmPullbackTensorBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ t t₁ v ef et TY J)
    ∀ (s : L ⋙ F ≅ U ⋙ L₁) (V A : Der[P]) (V₁ A₁ : Der[P₁])
      [ExactPairing V A] [ExactPairing V₁ A₁]
      (k : A ⟶ L.obj (G.obj E)) (k₁ : A₁ ⟶ L₁.obj (G₁.obj E))
      (c : V ⊗ L.obj B ⟶ S.obj Z) (c₁ : V₁ ⊗ L₁.obj B₁ ⟶ S₁.obj Z₁)
      (m : F.obj V ⟶ V₁) (d : F.obj A ⟶ A₁),
    η_ V₁ A₁ = ε F ≫ F.map (η_ V A) ≫ δ F V A ≫ (m ⊗ₘ d) →
    d ≫ k₁ = F.map k ≫ s.hom.app (G.obj E) ≫ L₁.map a →
    F.map c ≫ w = δ F V (L.obj B) ≫ (m ⊗ₘ (s.hom.app B ≫ L₁.map b)) ≫ c₁ →
    (show dmCohomGroup hY hT₁ hP₁ f₁ t₁ TY J₁ i from
      tensorLeftHomEquiv (𝟙_ Der[P₁]) V₁ A₁ (L₁.obj B₁)
        ((ρ_ A₁).hom ≫ k₁ ≫ L₁.map (dmExtBaseChangeMap hM hT hT₁ g u E J i x)) ≫ c₁) =
    dmCohomBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ t t₁ v ef et TY J i
      (tensorLeftHomEquiv (𝟙_ Der[P]) V A (L.obj B) ((ρ_ A).hom ≫ k ≫ L.map x) ≫ c) := by
  intro G G₁ U L L₁ F φ J₁ B B₁ Z Z₁ S S₁ a b w s V A V₁ A₁ _ _ k k₁ c c₁ m d hp hk hc
  let br : F.Braided := pullback_symmetric_monoidal _ _ φ
  have hx := dmTraceKernel_baseChange_class hM hT hT₁ hP hP₁ g u t t₁ v E J i x s
  exact traceKernel_map_curry F k (L.map x) c k₁
    (L₁.map (dmExtBaseChangeMap hM hT hT₁ g u E J i x)) c₁ m d
    (s.hom.app (G.obj E) ≫ L₁.map a) (s.hom.app B ≫ L₁.map b) w hp hk hx hc

end HodgeAtoms.Stack
