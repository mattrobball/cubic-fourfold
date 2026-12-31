module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback
open CategoryTheory.Limits.CategoricalPullback (swap swap_obj swap_map_heq)

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

set_option backward.isDefEq.respectTransparency false in
/-- On a square of stacks which is Cartesian on every test scheme and whose base map is
flat and representable, every comparison of relative cotangent complexes is invertible. -/
theorem cotangentDescent_isIso_of_flatSquare
    {M U B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (p' : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p'.vcomp q))
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hcart : ∀ Z : Scheme.{0},
      (squareComparison fib[π,⟨op Z⟩] fib[p',⟨op Z⟩] fib[p,⟨op Z⟩] fib[q,⟨op Z⟩]
        cell[e,⟨op Z⟩]).IsEquivalence)
    (P : RelativeDmCotangentPresentation p) (P' : RelativeDmCotangentPresentation p') :
    IsIso (@RelativeDmCotangentDescent M B U C hM hU hB hC p p' π q e P P'
      (by infer_instance) (by infer_instance)).val := by
  have hrep : IsRepresentableWith (fun _ _ _ => True) q :=
    ⟨hq.1, hq.2.1, fun W m => (hq.2.2 W m).elim fun R _ => ⟨R, trivial⟩⟩
  have hcart' : ∀ Z : Scheme.{0},
      (squareComparison fib[π,⟨op Z⟩] fib[p',⟨op Z⟩] fib[p,⟨op Z⟩] fib[q,⟨op Z⟩]
        (Cat.Hom.toNatIso
          { hom := e.hom.as.app ⟨op Z⟩
            inv := e.inv.as.app ⟨op Z⟩
            hom_inv_id := congrArg (fun m => m.as.app ⟨op Z⟩) e.hom_inv_id
            inv_hom_id := congrArg (fun m => m.as.app ⟨op Z⟩) e.inv_hom_id })).IsEquivalence := by
    intro Z
    have he : Pseudofunctor.StrongTrans.isoApp e ⟨op Z⟩ =
        { hom := e.hom.as.app ⟨op Z⟩
          inv := e.inv.as.app ⟨op Z⟩
          hom_inv_id := congrArg (fun m => m.as.app ⟨op Z⟩) e.hom_inv_id
          inv_hom_id := congrArg (fun m => m.as.app ⟨op Z⟩) e.inv_hom_id } :=
      Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom e ⟨op Z⟩)
    rw [← he]
    exact hcart Z
  obtain ⟨_, _, _, _, hc⟩ := stackCotangentFlatBaseChange hM hB hC p p' q
    hrep π e (Or.inr hq) hcart'
  exact hc P P' (by infer_instance) (by infer_instance)

set_option backward.isDefEq.respectTransparency false in
/-- Pasting a Cartesian square onto a flat Cartesian square gives an invertible comparison of
relative cotangent complexes on the outer rectangle. -/
theorem cotangentPastedComparison_isIso_of_flatSquare
    {M U B C : StackInGroupoids.{0}}
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (p' : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p'.vcomp q))
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hcart : ∀ Z : Scheme.{0},
      (squareComparison fib[π,⟨op Z⟩] fib[p',⟨op Z⟩] fib[p,⟨op Z⟩] fib[q,⟨op Z⟩]
        cell[e,⟨op Z⟩]).IsEquivalence)
    {T V : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T M)
    (k : StackInGroupoids.Hom V U) (π' : StackInGroupoids.Hom V T)
    (sq : @TwoCartesianSquareAt _ _ _ _ _ V.toSchPseudofunctor π g k π')
    (hT : IsDeligneMumford T) (hV : IsDeligneMumford V)
    (aB : SmoothAtlas B.toSchPseudofunctor) (aC : SmoothAtlas C.toSchPseudofunctor) :
    let βsq := cartesianSquareCell sq
    let pT := g.vcomp p
    let pV := k.vcomp p'
    let PT := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pT) hT hB aB
    let PV := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pV) hV hC aC
    let e' := (Pseudofunctor.StrongTrans.associator π' g p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) βsq.symm p ≪≫
      Pseudofunctor.StrongTrans.associator k π p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k e ≪≫
      (Pseudofunctor.StrongTrans.associator k p' q).symm
    let cT := (@RelativeDmCotangentDescent T B V C hT hV hB hC pT pV π' q e' PT PV
      (by infer_instance) (by infer_instance)).val
    IsIso cT := by
  have flip {W X Z S : Type 1} [Category.{0} W] [Category.{0} X]
      [Category.{0} Z] [Category.{0} S] (a : W ⥤ X) (u : W ⥤ Z) (r : X ⥤ S)
      (b : Z ⥤ S) (α : a ⋙ r ≅ u ⋙ b) (ha : (squareComparison a u r b α).IsEquivalence) :
      (squareComparison u a b r α.symm).IsEquivalence := by
    have he : squareComparison a u r b α ⋙ swap r b = squareComparison u a b r α.symm :=
      Functor.hext (fun x => swap_obj r b ((squareComparison a u r b α).obj x))
        (fun _ _ f => swap_map_heq r b ((squareComparison a u r b α).map f))
    rw [← he]
    infer_instance
  have left {X S Z W : SchPseudofunctor.{0}} {r : X ⟶ S} {b : Z ⟶ S}
      (Q : TwoCartesianSquare r b) (a : W ⟶ X) (u : W ⟶ Z)
      (hw : Q.apex = W) (ha : HEq Q.fst a) (hu : HEq Q.snd u) (z : Scheme.{0}ᵒᵖ) :
      (squareComparison fib[a,⟨z⟩] fib[u,⟨z⟩] fib[r,⟨z⟩] fib[b,⟨z⟩]
        cell[(TwoCartesianSquareAt.mk Q hw ha hu).comm,⟨z⟩]).IsEquivalence := by
    subst hw
    cases eq_of_heq ha
    cases eq_of_heq hu
    rw [TwoCartesianSquareAt.comm_mk_self]
    exact Q.isEquivalence z
  have paste {W X Z S R L : SchPseudofunctor.{0}}
      (a : W ⟶ X) (u : W ⟶ Z) (r : X ⟶ S) (b : Z ⟶ S) (α : a ≫ r ≅ u ≫ b)
      (d : X ⟶ R) (v : R ⟶ L) (w : S ⟶ L) (δ : r ≫ w ≅ d ≫ v)
      (z : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (ha : (squareComparison fib[a,z] fib[u,z] fib[r,z] fib[b,z] cell[α,z]).IsEquivalence)
      (hd : (squareComparison fib[r,z] fib[d,z] fib[w,z] fib[v,z] cell[δ,z]).IsEquivalence) :
      let e := (Pseudofunctor.StrongTrans.associator u b w).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α.symm w ≪≫
        Pseudofunctor.StrongTrans.associator a r w ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a δ ≪≫
        (Pseudofunctor.StrongTrans.associator a d v).symm
      (squareComparison fib[u,z] fib[a ≫ d,z] fib[b ≫ w,z] fib[v,z] cell[e,z]).IsEquivalence := by
    intro e
    have := flip _ _ _ _ _ hd
    have he : cell[e,z].symm = pasteFiller fib[a,z] fib[u,z] fib[r,z] fib[b,z] cell[α,z]
        fib[d,z] fib[v,z] fib[w,z] cell[δ,z].symm := by
      refine Iso.ext (NatTrans.ext (funext fun x => ?_))
      simp only [pasteFiller_hom_app, Iso.symm_hom, Cat.Hom.toNatIso_inv,
        Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_inv,
        Pseudofunctor.StrongTrans.isoApp_hom]
      have units {A B C : L.obj z} (f : A ⟶ B) (g : B ⟶ C) :
          (((𝟙 _ ≫ f) ≫ 𝟙 _) ≫ g) ≫ 𝟙 _ = f ≫ g := by
        simp only [Category.id_comp, Category.comp_id]
      exact units ((δ.inv.as.app z).toNatTrans.app (fib[a,z].obj x))
        (fib[w,z].map ((α.hom.as.app z).toNatTrans.app x))
    refine flip fib[a ≫ d,z] fib[u,z] fib[v,z] fib[b ≫ w,z] cell[e,z].symm ?_
    rw [he]
    exact (isEquivalence_squareComparison_paste_iff fib[a,z] fib[u,z] fib[r,z] fib[b,z]
      cell[α,z] fib[d,z] fib[v,z] fib[w,z] cell[δ,z].symm).2 ha
  intro βsq pT pV PT PV e' cT
  refine cotangentDescent_isIso_of_flatSquare hT hV hB hC pT q π' pV e' hq ?_ PT PV
  intro Z
  refine paste k π' π g βsq p' q p e ⟨op Z⟩ ?_ (hcart Z)
  dsimp only [βsq]
  rw [← cartesianSquareCell_eq sq]
  exact left sq.square k π' sq.apex_eq sq.fst_heq sq.snd_heq (op Z)

end HodgeAtoms.Stack
