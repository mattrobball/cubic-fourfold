module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.well_nigh_affine_coarse_mod_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.well_nigh_affine_v_lft
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.lft_of_integral_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The affine categorical moduli scheme of a well-nigh affine algebraic stack locally of
finite type over a locally Noetherian scheme is locally of finite type over the base (Conrad,
The Keel-Mori Theorem via Stacks, Theorem 1.1(1); Stacks Project, Lemma 106.13.4, Tag 0DUP). -/
@[blueprint "well_nigh_affine_coarse_locally_finite_type"]
theorem wellNighAffine_coarse_locallyOfFiniteType {S : Scheme.{u}} [IsLocallyNoetherian S]
    {X : StackOver S} (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : StackOver S) (hW : IsAlgebraicStack W.X)
    (g : StackOver.Hom W X) (hEt : IsRepresentableWith (HoldsViaSome @Etale) g.left)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W.X)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.X),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : Scheme.{u})
    (w : StackInGroupoids.Hom W.X (schemeStack U))
    (hInit : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W.X (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (uS : U ⟶ S)
    (hd₀ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map uS))) W.toBase)) :
    LocallyOfFiniteType uS := by
  classical
  -- Modifications into the discrete stack of a presheaf are equalities of strong transformations.
  have eq_of_mod : ∀ {F : SchPseudofunctor.{u}} {P : Scheme.{u}ᵒᵖ ⥤ Type u}
      {η θ : F.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P)},
      Nonempty (Pseudofunctor.StrongTrans.Modification η θ) → η = θ := by
    intro F P η θ ⟨m⟩
    apply strongTrans_eq_of_pt
    intro T x
    exact hom_eq P ((m.app ⟨op T⟩).toNatTrans.app x)
  have hWb : w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map uS)) = W.toBase :=
    eq_of_mod hd₀
  obtain ⟨q, hqint, hqsurj, hqapp, hmod⟩ := wellNighAffine_coarse_mod_map hW V hV v hv U w hInit
  have hvmod : v.vcomp w = HodgeAtoms.Stack.ofPresheafHom (yoneda.map q) :=
    eq_of_mod (P := yoneda.obj U) hmod
  have hWt : W.toBase = g.left.vcomp X.toBase := (Over.w g).symm
  have hcompV : (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map uS)) =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (q ≫ uS)) := by
    rw [CategoryTheory.Functor.map_comp]
    exact (eq_of_mod ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp
      (yoneda.map q) (yoneda.map uS)).hom.as⟩).symm
  -- `v.vcomp (w.vcomp uS) = (v.vcomp w).vcomp uS` is the bicategory associativity; both sides
  -- land in the discrete stack of `yoneda.obj S`, so a modification is an equality.
  have hA : (v.vcomp w).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map uS)) =
      v.vcomp W.toBase := by
    rw [← hWb]
    exact eq_of_mod ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator
      v w (HodgeAtoms.Stack.ofPresheafHom (yoneda.map uS))).hom.as⟩
  have hB : (v.vcomp g.left).vcomp X.toBase = v.vcomp W.toBase := by
    rw [hWt]
    exact eq_of_mod ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator
      v g.left X.toBase).hom.as⟩
  have hM : (v.vcomp g.left).vcomp X.toBase =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (q ≫ uS)) := by
    rw [hB, ← hA, hvmod]
    exact hcompV
  have hv' : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) v := by
    refine ⟨(schemeStack V).isGroupoid, W.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hv T t
    exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
      ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩
  have hLFT := wellNighAffine_v_locallyOfFiniteType hFT g hEt V v hv'
  have hLFT' : LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans
      (X := yoneda.obj V) (Y := yoneda.obj S)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (q ≫ uS))))) := by
    rw [← hM]
    exact hLFT
  have hpre : yoneda.preimage (yoneda.map (q ≫ uS)) = q ≫ uS :=
    yoneda.map_injective (by rw [Functor.map_preimage])
  rw [show homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj S)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (q ≫ uS))) = yoneda.map (q ≫ uS) from rfl,
    hpre] at hLFT'
  exact @lft_of_integral_surjective S U V ‹IsLocallyNoetherian S› uS q hqint hqsurj hqapp hLFT'

end HodgeAtoms.Stack
