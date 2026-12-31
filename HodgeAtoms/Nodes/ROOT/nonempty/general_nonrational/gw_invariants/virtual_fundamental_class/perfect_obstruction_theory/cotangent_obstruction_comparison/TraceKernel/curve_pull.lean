module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Cancelling the two associativity squares and the middle whiskering square
identifies transport before and after restriction. -/
theorem traceKernel_curve_pull_pasting {𝒞 : Type*} [Category* 𝒞]
    {A B C D E F G H I : 𝒞}
    (aa : A ≅ B) (ev : D ≅ E)
    {j : A ⟶ C} {ee : C ⟶ D} {ar : B ⟶ E}
    {l : C ⟶ F} {ff : F ⟶ G} {vl : D ⟶ G}
    {y : H ⟶ F} {yi : F ⟶ H} {fv : G ⟶ I}
    {Z : 𝒞} {gg : H ⟶ Z} {gv : Z ⟶ I}
    (hj : j ≫ ee ≫ ev.hom = aa.hom ≫ ar)
    (hl : l ≫ ff = ee ≫ vl)
    (hy : y ≫ ff ≫ fv = gg ≫ gv) (hi : yi ≫ y = 𝟙 _) :
    ar ≫ ev.inv ≫ vl ≫ fv = aa.inv ≫ j ≫ l ≫ yi ≫ gg ≫ gv := by
  rw [← cancel_epi aa.hom, ← reassoc_of% hj, Iso.hom_inv_id_assoc,
    ← hy, ← Category.assoc yi, hi, Category.id_comp, reassoc_of% hl, Iso.hom_inv_id_assoc]

/-- Pull the map contracted by the trace kernel to a model of the curve.
The resulting comparison cell is the one used in cotangent descent. -/
theorem traceKernel_curve_pull
    {M U T P X : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    (π : StackInGroupoids.Hom U M) (g : StackInGroupoids.Hom T M)
    (r : StackInGroupoids.Hom P U) (t : StackInGroupoids.Hom P T)
    (v : StackInGroupoids.Hom X P) (c : Cell(P, M; r.vcomp π, t.vcomp g))
    (E : Der[M]) (A : Der[U]) (J : Der[T])
    (k : A ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (x : (dmStackDerivedPullback g hM hT).obj E ⟶ J) :
    let θ : Cell(X, M; (v.vcomp r).vcomp π, (v.vcomp t).vcomp g) :=
      Bicategory.associator (B := SchPseudofunctor.{0}) v r π ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) v t g).symm
    let e := (dmDerivedPullbackCompIso π r hM hU hP).inv.app E ≫
      (dmEtaleDerivedTwoMorphism hM hP c).hom.app E ≫
      (dmDerivedPullbackCompIso g t hM hT hP).hom.app E
    let e' := (dmDerivedPullbackCompIso π (v.vcomp r) hM hU hX).inv.app E ≫
      (dmEtaleDerivedTwoMorphism hM hX θ).hom.app E ≫
      (dmDerivedPullbackCompIso g (v.vcomp t) hM hT hX).hom.app E
    let R := dmStackDerivedPullback r hU hP
    let L := dmStackDerivedPullback t hT hP
    let F := dmStackDerivedPullback v hP hX
    (dmDerivedPullbackCompIso r v hU hP hX).hom.app A ≫
        F.map (R.map k ≫ e ≫ L.map x) =
      (dmStackDerivedPullback (v.vcomp r) hU hX).map k ≫ e' ≫
        (dmStackDerivedPullback (v.vcomp t) hT hX).map x ≫
          (dmDerivedPullbackCompIso t v hT hP hX).hom.app J := by
  intro θ e e' R L F
  have hj := dmDerivedPullbackCompIso_assoc_app hM hU hP hX π r v E
  have hl := dmDerivedPullbackCompIso_whiskerLeft_app hM hP hX v c E
  have hy := dmDerivedPullbackCompIso_assoc_app hM hT hP hX g t v E
  have hn := (dmDerivedPullbackCompIso r v hU hP hX).hom.naturality k
  have ht := (dmDerivedPullbackCompIso t v hT hP hX).hom.naturality x
  simp only [Functor.comp_map] at hn ht
  dsimp only [R, L, F]
  rw [Functor.map_comp, Functor.map_comp, ← reassoc_of% hn, ht]
  congr 1
  let a := Bicategory.associator (B := SchPseudofunctor.{0}) v t g
  have hi : (dmEtaleDerivedTwoMorphism hM hX a.symm).hom.app E ≫
      (dmEtaleDerivedTwoMorphism hM hX a).hom.app E = 𝟙 _ := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app]
  have H := traceKernel_curve_pull_pasting
    ((dmDerivedPullbackCompIso π (v.vcomp r) hM hU hX).app E)
    (F.mapIso ((dmDerivedPullbackCompIso π r hM hU hP).app E))
    hj hl hy hi
  dsimp only [e, e', θ]
  simp only [Functor.map_comp, dmEtaleDerivedTwoMorphism_trans_app, Category.assoc]
  exact (reassoc_of% H) _

end HodgeAtoms.Stack
