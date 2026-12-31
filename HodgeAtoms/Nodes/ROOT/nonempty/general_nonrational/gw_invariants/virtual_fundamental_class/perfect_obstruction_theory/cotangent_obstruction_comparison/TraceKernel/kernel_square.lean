module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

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

/-- Naturality of the kernel comparison square at a morphism of coefficient complexes. -/
@[blueprint "HodgeAtoms.Stack.dmTraceKernel_kernel_square"]
theorem dmTraceKernel_kernel_square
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
    (E : Der[M]) (A : Der[U])
    (k : A ⟶ (dmStackDerivedPullback π hM hU).obj E) :
    let G := dmStackDerivedPullback g hM hT
    let L := dmStackDerivedPullback π hM hU
    let F := dmStackDerivedPullback v hP hP₁
    let L₁ := dmStackDerivedPullback t₁ hT₁ hP₁
    let R := dmStackDerivedPullback r hU hP
    let R₁ := dmStackDerivedPullback r₁ hU hP₁
    let d := (dmDerivedPullbackCompIso r v hU hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hU hP₁ er
    let s := (dmDerivedPullbackCompIso t v hT hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hT hP₁ et ≪≫
      dmDerivedPullbackCompIso u t₁ hT hT₁ hP₁
    let q := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hP g t).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hP c).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hP π r
    let q₁ := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT₁ hP₁ (u.vcomp g) t₁).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hP₁ c₁).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hP₁ π r₁
    d.hom.app A ≫ (R₁.map k ≫ q₁.inv.app E) =
      F.map (R.map k ≫ q.inv.app E) ≫ s.hom.app (G.obj E) ≫
        L₁.map ((dmDerivedPullbackCompIso g u hM hT hT₁).inv.app E) := by
  intro G L F L₁ R R₁ d s q q₁
  have hcomp : ∀ {X Y Z : StackInGroupoids.{0}}
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
      (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y),
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hX hY hZ f g =
        dmDerivedPullbackCompIso f g hX hY hZ := by
    intro X Y Z hX hY hZ f g
    exact dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2
      hX hY hZ f g
  have hk : d.hom.app (L.obj E) ≫ q₁.inv.app E =
      F.map (q.inv.app E) ≫ s.hom.app (G.obj E) ≫
        L₁.map ((dmDerivedPullbackCompIso g u hM hT hT₁).inv.app E) := by
    have h := dmTraceKernel_kernel_paste hM hU hT hT₁ hP hP₁ π g u r r₁ t t₁ v c c₁ er et hc E
    simp only [G, L, F, L₁, d, s, q, q₁, hcomp] at h ⊢
    exact h
  have hd : d.hom.app A ≫ R₁.map k = F.map (R.map k) ≫ d.hom.app (L.obj E) := by
    simpa only [Functor.comp_map] using (d.hom.naturality k).symm
  rw [← Category.assoc (f := d.hom.app A) (g := R₁.map k) (h := q₁.inv.app E)]
  rw [hd]
  rw [Category.assoc]
  rw [hk]
  rw [← Category.assoc (f := F.map (R.map k)) (g := F.map (q.inv.app E))
    (h := s.hom.app (G.obj E) ≫ L₁.map ((dmDerivedPullbackCompIso g u hM hT hT₁).inv.app E))]
  rw [← Functor.map_comp]

end HodgeAtoms.Stack
