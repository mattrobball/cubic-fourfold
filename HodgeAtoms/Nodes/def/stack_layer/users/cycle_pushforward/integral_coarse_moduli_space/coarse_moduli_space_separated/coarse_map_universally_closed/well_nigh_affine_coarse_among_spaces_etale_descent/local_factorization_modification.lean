module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.points_lift_of_jointly_surjective
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If `h` agrees on every point that factors through a chart, then it is isomorphic to the composite of `w` with `d₀`. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_etale_descent.local_factorization_modification"]
theorem wellNighAffineCoarseAmongSpacesEtaleDescentLocalFactorizationModification
    (W : StackInGroupoids.{u}) (U : Scheme.{u})
    (w : StackInGroupoids.Hom W (schemeStack U))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (I : Type u) (B : I → Scheme.{u}) (e : ∀ i, B i ⟶ U)
    (d : ∀ i, AlgSpace.ofScheme.obj (B i) ⟶ A)
    (hEt : ∀ i, Etale (e i))
    (hCover : ∀ p : Points (yoneda.obj U),
      ∃ i, p ∈ Set.range (Points.map (AlgSpace.ofScheme.map (e i)).hom))
    (d₀ : AlgSpace.ofScheme.obj U ⟶ A)
    (hRestriction : ∀ i (T : Scheme.{u}) (t : T ⟶ B i),
      d₀.hom.app (op T) (t ≫ e i) = (d i).hom.app (op T) t)
    (hFactor : ∀ i (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
        (t : T ⟶ B i),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ e i →
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = (d i).hom.app (op T) t) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)) h) := by
  have discSub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op S⟩) (f g : x ⟶ y), f = g := by
    intro F S x y f g; cases f; cases g; congr
  have key : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      pt A.obj (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)).app ⟨op T⟩).toFunctor.obj x) =
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    have hA : pt A.obj (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)).app ⟨op T⟩).toFunctor.obj x) =
        d₀.hom.app (op T) (pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x)) := rfl
    rw [hA]
    set u : T ⟶ U := pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) with hu
    have hB : Presieve.ofArrows B e ∈ AlgebraicGeometry.Scheme.fppfPrecoverage U := by
      have hcov : ∀ p : Points (yoneda.obj U),
          ∃ i, ∃ y : Points (yoneda.obj (B i)),
            Points.map (yoneda.map (e i)) y = p := by
        intro p
        obtain ⟨i, hi⟩ := hCover p
        obtain ⟨y, hy⟩ := hi
        exact ⟨i, y, hy⟩
      have hcoverPts : ∀ x : U, ∃ i, x ∈ Set.range ⇑(e i) := by
        intro x
        obtain ⟨i, y, hy⟩ := jointly_surjective_of_points_lift e hcov x
        exact ⟨i, y, hy⟩
      exact (AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff
        (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation)).mpr
        ⟨hcoverPts, fun i => ⟨(Etale.iff_flat_and_formallyUnramified.mp (hEt i)).1,
          (Etale.iff_flat_and_formallyUnramified.mp (hEt i)).2.2⟩⟩
    have hT : (Presieve.ofArrows B e).pullbackArrows u ∈ AlgebraicGeometry.Scheme.fppfPrecoverage T := by
      exact Precoverage.pullbackArrows_mem u hB
    have hSheaf : Presieve.IsSheaf AlgebraicGeometry.Scheme.fppfTopology A.obj :=
      (isSheaf_iff_isSheaf_of_type _ _).1 A.property.isSheaf
    have hIsSheafFor : Presieve.IsSheafFor A.obj ((Presieve.ofArrows B e).pullbackArrows u) := by
      have h := (Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange
        (J := AlgebraicGeometry.Scheme.fppfPrecoverage) A.obj).1 hSheaf
      exact h _ hT
    apply hIsSheafFor.isSeparatedFor.ext
    intro Y f hf
    obtain ⟨W, k, hk⟩ := hf
    obtain ⟨i⟩ := hk
    have hcond : Limits.pullback.fst (e i) u ≫ e i = Limits.pullback.snd (e i) u ≫ u :=
      Limits.pullback.condition
    let xi : W.toSchPseudofunctor.obj ⟨op (Limits.pullback (e i) u)⟩ :=
      (W.toSchPseudofunctor.map (Limits.pullback.snd (e i) u).op.toLoc).toFunctor.obj x
    have hFactorize : pt (yoneda.obj U)
        ((w.app ⟨op (Limits.pullback (e i) u)⟩).toFunctor.obj xi) =
        Limits.pullback.fst (e i) u ≫ e i := by
      have hnat : pt (yoneda.obj U)
            ((w.app ⟨op (Limits.pullback (e i) u)⟩).toFunctor.obj xi) =
          pt (yoneda.obj U) (((schemeStack U).toSchPseudofunctor.map
            (Limits.pullback.snd (e i) u).op.toLoc).toFunctor.obj
            ((w.app ⟨op T⟩).toFunctor.obj x)) :=
        hom_eq (yoneda.obj U) ((Cat.Hom.toNatIso
          (w.naturality (Limits.pullback.snd (e i) u).op.toLoc)).hom.app x)
      have hpt : pt (yoneda.obj U)
            ((w.app ⟨op (Limits.pullback (e i) u)⟩).toFunctor.obj xi) =
          (yoneda.obj U).map (Limits.pullback.snd (e i) u).op u :=
        hnat.trans (pt_map (yoneda.obj U) (Limits.pullback.snd (e i) u)
          ((w.app ⟨op T⟩).toFunctor.obj x))
      rw [hpt]
      exact hcond.symm
    have hH : pt A.obj
        ((h.app ⟨op (Limits.pullback (e i) u)⟩).toFunctor.obj xi) =
        (d i).hom.app (op (Limits.pullback (e i) u)) (Limits.pullback.fst (e i) u) :=
      hFactor i _ xi _ hFactorize
    have hL : A.obj.map (Limits.pullback.snd (e i) u).op
        (d₀.hom.app (op T) u) =
        (d i).hom.app (op (Limits.pullback (e i) u)) (Limits.pullback.fst (e i) u) := by
      calc A.obj.map (Limits.pullback.snd (e i) u).op
              (d₀.hom.app (op T) u)
          = d₀.hom.app (op (Limits.pullback (e i) u))
              (Limits.pullback.snd (e i) u ≫ u) :=
            (NatTrans.naturality_apply d₀.hom (Limits.pullback.snd (e i) u).op u).symm
        _ = d₀.hom.app (op (Limits.pullback (e i) u))
              (Limits.pullback.fst (e i) u ≫ e i) := by rw [← hcond]
        _ = (d i).hom.app (op (Limits.pullback (e i) u)) (Limits.pullback.fst (e i) u) :=
            hRestriction i _ _
    have hR : A.obj.map (Limits.pullback.snd (e i) u).op
        (pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x)) =
        (d i).hom.app (op (Limits.pullback (e i) u)) (Limits.pullback.fst (e i) u) := by
      have hnat_h : pt A.obj
            ((h.app ⟨op (Limits.pullback (e i) u)⟩).toFunctor.obj xi) =
          pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map
            (Limits.pullback.snd (e i) u).op.toLoc).toFunctor.obj
            ((h.app ⟨op T⟩).toFunctor.obj x)) :=
        hom_eq A.obj ((Cat.Hom.toNatIso
          (h.naturality (Limits.pullback.snd (e i) u).op.toLoc)).hom.app x)
      have hpt_h : pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map
            (Limits.pullback.snd (e i) u).op.toLoc).toFunctor.obj
            ((h.app ⟨op T⟩).toFunctor.obj x)) =
          A.obj.map (Limits.pullback.snd (e i) u).op
            (pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x)) :=
        pt_map A.obj (Limits.pullback.snd (e i) u)
          ((h.app ⟨op T⟩).toFunctor.obj x)
      exact (hnat_h.trans hpt_h).symm.trans hH
    exact hL.trans hR.symm
  refine ⟨{
    app := fun d => Cat.Hom₂.ofNatTrans
      { app := fun x => homOfEq A.obj (key d.as.unop x)
        naturality := fun _ _ _ => discSub A.obj d.as.unop _ _ _ _ }
    naturality := fun {a b} _ => by
      ext x
      exact discSub A.obj b.as.unop _ _ _ _ }⟩

end HodgeAtoms.Stack
