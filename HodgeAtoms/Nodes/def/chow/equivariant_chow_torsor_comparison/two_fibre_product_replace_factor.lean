module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Replacing a factor of a 2-fibre product by an equivalent stack -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A morphism of the stacks underlying two stacks over `S` which is compatible with morphisms over `S`
to a third stack over `S` lies over `S`. -/
private theorem over_of_iso {S : Scheme.{u}} {P P' X' : StackOver S}
    (d : StackInGroupoids.Hom P.X P'.X) (a : StackOver.Hom P' X') (b : StackOver.Hom P X')
    (θ : @Iso (P.X.toSchPseudofunctor ⟶ X'.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (d.vcomp a.left) b.left) :
    d.vcomp P'.toBase = P.toBase := by
  let z : X'.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := X'.toBase
  have h₁ : (d.vcomp a.left).vcomp X'.toBase = b.left.vcomp X'.toBase :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ z)
  have h₂ : d.vcomp (a.left.vcomp X'.toBase) = (d.vcomp a.left).vcomp X'.toBase :=
    (hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.associator d a.left X'.toBase)).symm
  have h₃ : a.left.vcomp X'.toBase = P'.toBase := Over.w a
  have h₄ : b.left.vcomp X'.toBase = P.toBase := Over.w b
  exact (congrArg (fun m : StackInGroupoids.Hom P'.X (schemeStack S) => d.vcomp m) h₃.symm).trans
    (h₂.trans (h₁.trans h₄))

/-- Let `q : X ⟶ Q` and `c : C ⟶ Q` be morphisms of stacks over `S` and `e : X ⟶ X'` an equivalence over
`S`. Then `q` factors up to isomorphism through a morphism `q' : X' ⟶ Q`, and `X ×_Q C` is equivalent to
`X' ×_Q C` over `S`, compatibly with `e` and the first projections. -/
theorem exists_twoFibreProduct_replace_factor {S : Scheme.{u}} {X X' C Q : StackOver S}
    (q : StackOver.Hom X Q) (c : StackOver.Hom C Q) (e : StackOver.Hom X X')
    (he : e.left.IsFiberwiseEquiv) :
    ∃ (q' : StackOver.Hom X' Q)
      (ψ : StackOver.Hom (StackOver.twoFibreProduct q c) (StackOver.twoFibreProduct q' c))
      (ψ' : StackOver.Hom (StackOver.twoFibreProduct q' c) (StackOver.twoFibreProduct q c)),
      ψ.left.IsFiberwiseEquiv ∧ ψ'.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso (X.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (e.left.vcomp q'.left) q.left) ∧
      Nonempty (@Iso ((StackOver.twoFibreProduct q c).X.toSchPseudofunctor ⟶
          (StackOver.twoFibreProduct q c).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (ψ.left.vcomp ψ'.left)
        (Pseudofunctor.StrongTrans.id _)) ∧
      Nonempty (@Iso ((StackOver.twoFibreProduct q' c).X.toSchPseudofunctor ⟶
          (StackOver.twoFibreProduct q' c).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (ψ'.left.vcomp ψ.left)
        (Pseudofunctor.StrongTrans.id _)) ∧
      Nonempty (@Iso ((StackOver.twoFibreProduct q c).X.toSchPseudofunctor ⟶
          X'.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (ψ.left.vcomp (StackOver.twoFibreProductFst q' c).left)
        ((StackOver.twoFibreProductFst q c).left.vcomp e.left)) := by
  obtain ⟨e', -, -, ⟨i⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  let q' : StackOver.Hom X' Q :=
    Over.homMk (e'.left ≫ q.left) (by rw [Category.assoc, Over.w q, Over.w e'])
  let u : X.X.toSchPseudofunctor ⟶ X'.X.toSchPseudofunctor := e.left
  let u' : X'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := e'.left
  let v : X.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := q.left
  let i' : u ≫ u' ≅ 𝟙 _ := i
  let κ : u ≫ u' ≫ v ≅ v := (α_ u u' v).symm ≪≫ Bicategory.whiskerRightIso i' v ≪≫ λ_ v
  have h₁ := stackTwoFibreProductCartesianCell_isTwoCartesian q'.left c.left
  have h₂ := stackTwoFibreProductCartesianCell_isTwoCartesian q.left c.left
  obtain ⟨d, hd, j, hj⟩ := exists_equiv_of_isTwoCartesian_over h₁ h₂ e.left he κ.hom.as
    fun U => ⟨κ.inv.as.app U, congrArg (fun x => x.as.app U) κ.hom_inv_id,
      congrArg (fun x => x.as.app U) κ.inv_hom_id⟩
  let pe : StackOver.Hom (StackOver.twoFibreProduct q c) X' :=
    Over.homMk ((StackOver.twoFibreProductFst q c).left ≫ e.left)
      (by rw [Category.assoc, Over.w e, Over.w (StackOver.twoFibreProductFst q c)])
  let θ : @Iso ((StackOver.twoFibreProduct q c).X.toSchPseudofunctor ⟶ X'.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (d.vcomp (StackOver.twoFibreProductFst q' c).left)
      ((StackOver.twoFibreProductFst q c).left.vcomp e.left) :=
    Pseudofunctor.StrongTrans.isoMk (fun a => @asIso _ _ _ _ (j.app a) (hj a)) (fun g => j.naturality g)
  let ψ : StackOver.Hom (StackOver.twoFibreProduct q c) (StackOver.twoFibreProduct q' c) :=
    Over.homMk d (over_of_iso d (StackOver.twoFibreProductFst q' c)
      pe θ)
  obtain ⟨ψ', hψ', ⟨i₁⟩, ⟨i₂⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv ψ hd
  exact ⟨q', ψ, ψ', hd, hψ', ⟨κ⟩, ⟨i₂⟩, ⟨i₁⟩, ⟨θ⟩⟩

end HodgeAtoms.Stack
