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

/-- Cancellation in the diagram comparing the two ways around a pasted
pullback square with a change of the outer projection. -/
theorem traceKernel_pasting {𝒞 : Type*} [Category* 𝒞]
    {A B C D E F G H A' B' C' D' E' F' G' L N : 𝒞}
    {a : A ⟶ B} {b : B ⟶ C} {z : D ⟶ C} {zi : C ⟶ D}
    {j : A ⟶ E} {l : E ⟶ F} {y : G ⟶ F} {yi : F ⟶ G} {p : G ⟶ D}
    {aa : A ⟶ A'} [Epi aa] (ar : A' ≅ L) (bb : B ≅ B') {cc : C ⟶ C'}
    {dd : D ⟶ D'} {ee : E ⟶ E'} {ff : F ⟶ F'} {gg : G ⟶ G'}
    (ev : E' ≅ L) (gv : G' ≅ N) (zz : C' ≅ H)
    {fv : F' ⟶ N} {dv : D' ⟶ H} {er : A' ⟶ B'} {et : G' ⟶ D'} {vl : E' ⟶ F'}
    (ha : a ≫ bb.hom = aa ≫ er)
    (hz : z ≫ cc ≫ zz.hom = dd ≫ dv)
    (hj : j ≫ ee ≫ ev.hom = aa ≫ ar.hom)
    (hl : l ≫ ff = ee ≫ vl)
    (hy : y ≫ ff ≫ fv = gg ≫ gv.hom)
    (hp : p ≫ dd = gg ≫ et)
    (h : a ≫ b ≫ zi = j ≫ l ≫ yi ≫ p)
    (iz : zi ≫ z = 𝟙 _) (iy : yi ≫ y = 𝟙 _) :
    ar.inv ≫ er ≫ bb.inv ≫ b ≫ cc =
      ev.inv ≫ vl ≫ fv ≫ gv.inv ≫ et ≫ dv ≫ zz.inv := by
  have hz' : cc ≫ zz.hom = zi ≫ dd ≫ dv := by
    rw [← hz, ← Category.assoc, iz, Category.id_comp]
  have hy' : yi ≫ gg = ff ≫ fv ≫ gv.inv := by
    apply (cancel_mono gv.hom).mp
    rw [Category.assoc, ← hy, ← Category.assoc, iy, Category.id_comp]
    simp
  apply (cancel_epi (aa ≫ ar.hom)).mp
  apply (cancel_mono zz.hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← reassoc_of% ha, Iso.hom_inv_id_assoc, hz', reassoc_of% h,
    reassoc_of% hp, reassoc_of% hy', reassoc_of% hl, ← reassoc_of% hj, Iso.hom_inv_id_assoc]

/-- The derived square used by the test kernel is compatible with a
change of the test and any compatible choices of projection cells. -/
theorem dmTraceKernel_kernel_paste
    {M U T T₁ P P₁ : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (π : StackInGroupoids.Hom U M)
    (g : StackInGroupoids.Hom T M) (u : StackInGroupoids.Hom T₁ T)
    (r : StackInGroupoids.Hom P U) (r₁ : StackInGroupoids.Hom P₁ U)
    (t : StackInGroupoids.Hom P T) (t₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (c : Cell(P, M; r.vcomp π, t.vcomp g))
    (c₁ : Cell(P₁, M; r₁.vcomp π, t₁.vcomp (u.vcomp g)))
    (er : Cell(P₁, U; v.vcomp r, r₁))
    (et : Cell(P₁, T; v.vcomp t, t₁.vcomp u))
    (hc : Bicategory.whiskerRight (B := SchPseudofunctor.{0}) er.hom π ≫ c₁.hom ≫
          (Pseudofunctor.StrongTrans.associator t₁ u g).inv =
        (Pseudofunctor.StrongTrans.associator v r π).hom ≫
          Bicategory.whiskerLeft (B := SchPseudofunctor.{0}) v c.hom ≫
          (Pseudofunctor.StrongTrans.associator v t g).inv ≫
          Bicategory.whiskerRight (B := SchPseudofunctor.{0}) et.hom g)
    (E : Der[M]) :
    let G := dmStackDerivedPullback g hM hT
    let L := dmStackDerivedPullback π hM hU
    let F := dmStackDerivedPullback v hP hP₁
    let L₁ := dmStackDerivedPullback t₁ hT₁ hP₁
    let d := (dmDerivedPullbackCompIso r v hU hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hU hP₁ er
    let s := (dmDerivedPullbackCompIso t v hT hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hT hP₁ et ≪≫
      dmDerivedPullbackCompIso u t₁ hT hT₁ hP₁
    let q := (dmDerivedPullbackCompIso g t hM hT hP).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hP c).symm ≪≫ dmDerivedPullbackCompIso π r hM hU hP
    let q₁ := (dmDerivedPullbackCompIso (u.vcomp g) t₁ hM hT₁ hP₁).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hP₁ c₁).symm ≪≫ dmDerivedPullbackCompIso π r₁ hM hU hP₁
    d.hom.app (L.obj E) ≫ q₁.inv.app E =
      F.map (q.inv.app E) ≫ s.hom.app (G.obj E) ≫
        L₁.map ((dmDerivedPullbackCompIso g u hM hT hT₁).inv.app E) := by
  intro G L F L₁ d s q q₁
  have he : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) er π ≪≫ c₁ ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) t₁ u g).symm =
      Bicategory.associator (B := SchPseudofunctor.{0}) v r π ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) v t g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) et g :=
    by apply Iso.ext; exact hc
  have ho := congrArg (fun e => (dmEtaleDerivedTwoMorphism hM hP₁ e).hom.app E) he
  simp only [dmEtaleDerivedTwoMorphism_trans_app] at ho
  have hi : ∀ {a b : P₁.toSchPseudofunctor ⟶ M.toSchPseudofunctor} (e : a ≅ b),
      (dmEtaleDerivedTwoMorphism hM hP₁ e.symm).hom.app E ≫
        (dmEtaleDerivedTwoMorphism hM hP₁ e).hom.app E = 𝟙 _ := by
    intro a b e
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app]
  have ha := dmDerivedPullbackCompIso_whiskerRight_app hM hU hP₁ π er E
  have hz := dmDerivedPullbackCompIso_assoc_app hM hT hT₁ hP₁ g u t₁ E
  have hj := dmDerivedPullbackCompIso_assoc_app hM hU hP hP₁ π r v E
  have hl := dmDerivedPullbackCompIso_whiskerLeft_app hM hP hP₁ v c E
  have hy := dmDerivedPullbackCompIso_assoc_app hM hT hP hP₁ g t v E
  have hp := dmDerivedPullbackCompIso_whiskerRight_app hM hT hP₁ g et E
  have hh := traceKernel_pasting
    ((dmDerivedPullbackCompIso r v hU hP hP₁).app (L.obj E))
    ((dmDerivedPullbackCompIso π r₁ hM hU hP₁).app E)
    (F.mapIso ((dmDerivedPullbackCompIso π r hM hU hP).app E))
    ((dmDerivedPullbackCompIso t v hT hP hP₁).app (G.obj E))
    (L₁.mapIso ((dmDerivedPullbackCompIso g u hM hT hT₁).app E))
    ha hz hj hl hy hp ho (hi (Bicategory.associator (B := SchPseudofunctor.{0}) t₁ u g)) (hi (Bicategory.associator (B := SchPseudofunctor.{0}) v t g))
  simp only [d, s, q, q₁, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    NatTrans.comp_app, Functor.map_comp, Category.assoc]
  exact hh

end HodgeAtoms.Stack
