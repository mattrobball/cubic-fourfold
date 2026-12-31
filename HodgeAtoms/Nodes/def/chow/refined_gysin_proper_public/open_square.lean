module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF

/-!
# The open part of a map of deformation spaces

Outside the zero fibre a deformation space over `Z` is the product of `Z` with the punctured affine
line. So a map of deformation spaces over a map `p : Z₁ ⟶ Z` that preserves the parameters is
Cartesian over `p` there, whether or not `p` is flat.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two maps to the stack of a scheme agree if they agree after a monomorphism of schemes. -/
private theorem eq_of_vcomp_schemeStackMap_iso {X : StackInGroupoids.{u}} {U T : Scheme.{u}}
    (i : U ⟶ T) [Mono i] {f f' : StackInGroupoids.Hom X (schemeStack U)}
    (h : Nonempty (@Iso (X.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.vcomp (schemeStackMap i))
      (f'.vcomp (schemeStackMap i)))) : f = f' := by
  obtain ⟨e⟩ := h
  obtain ⟨e', -⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF
    (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
      schemeStackMap i)
    (fun b => ⟨⟨fun {x y} k => ⟨Discrete.Hom.mk ((cancel_mono i).mp
      (show x.down.as ≫ i = y.down.as ≫ i from Discrete.Hom.eq k)), Discrete.hom_eq⟩⟩,
      ⟨fun {x y f g} _ => Discrete.hom_eq⟩⟩)
    (F := f) (G := f') e
  exact hom_schemeStack_eq_of_iso e'

/-- Let `b` and `b₁` be the maps to a subscheme `U ⟶ T` that lift the restrictions `j ≫ t` and
`j₁ ≫ t₁` of maps to `T`. If `m` carries `t` to `t₁` and `o` is its restriction, then `o` carries `b` to
`b₁`. -/
private theorem eq_vcomp_of_restriction {X X₁ Y Y₁ : StackInGroupoids.{u}} {U T : Scheme.{u}}
    (i : U ⟶ T) [Mono i]
    {b : X.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {b₁ : X₁.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {j : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {j₁ : X₁.toSchPseudofunctor ⟶ Y₁.toSchPseudofunctor}
    {m : Y₁.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {o : X₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {t : Y.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor}
    {t₁ : Y₁.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor}
    (hb : b ≫ schemeStackMap i = j ≫ t) (hb₁ : b₁ ≫ schemeStackMap i = j₁ ≫ t₁)
    (ht : m ≫ t = t₁) (h : Nonempty (o ≫ j ≅ j₁ ≫ m)) : b₁ = o ≫ b := by
  obtain ⟨χ⟩ := h
  subst ht
  exact eq_of_vcomp_schemeStackMap_iso i ⟨eqToIso hb₁ ≪≫ (α_ j₁ m t).symm ≪≫
    Bicategory.whiskerRightIso χ.symm t ≪≫ α_ o j t ≪≫
    Bicategory.whiskerLeftIso o (eqToIso hb.symm) ≪≫ (α_ o b (schemeStackMap i)).symm⟩

/-- The restriction of a commuting square along compatible maps commutes. -/
private theorem nonempty_iso_restriction {X X₁ Y Y₁ Z Z₁ : StackInGroupoids.{u}}
    {j : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {j₁ : X₁.toSchPseudofunctor ⟶ Y₁.toSchPseudofunctor}
    {m : Y₁.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {o : X₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {P : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {P₁ : Y₁.toSchPseudofunctor ⟶ Z₁.toSchPseudofunctor}
    {p : Z₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (h : Nonempty (o ≫ j ≅ j₁ ≫ m)) (h' : Nonempty (m ≫ P ≅ P₁ ≫ p)) :
    Nonempty (o ≫ j ≫ P ≅ (j₁ ≫ P₁) ≫ p) := by
  obtain ⟨χ⟩ := h
  obtain ⟨μ⟩ := h'
  exact ⟨(α_ o j P).symm ≪≫ Bicategory.whiskerRightIso χ P ≪≫ α_ j₁ m P ≪≫
    Bicategory.whiskerLeftIso j₁ μ ≪≫ (α_ j₁ P₁ p).symm⟩

/-- **The open part of a map of deformation spaces is Cartesian.** Suppose that the complements of
the zero fibres of `D` and `D₁` are the products of `Z` and `Z₁` with the punctured affine line. Let
`m : D₁ ⟶ D` preserve the parameters and commute with the projections and `p : Z₁ ⟶ Z`, and let `o`
be its restriction to the complements. Then the square of `o` over `p` is 2-Cartesian. -/
theorem isTwoCartesian_openProjection {B : Scheme.{u}} {W Z W₁ Z₁ : StackOver B}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hopen : let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
      ∃ b : StackInGroupoids.Hom (D.zero.openComplement D.total).1.X (schemeStack G.toScheme),
        b.vcomp (schemeStackMap G.ι) =
          (D.zero.openComplement D.total).2.left.vcomp D.parameter ∧
        IsTwoCartesian D.openProjection.left b Z.toBase
          (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B))))
    (hopen₁ : let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
      ∃ b : StackInGroupoids.Hom (D₁.zero.openComplement D₁.total).1.X (schemeStack G.toScheme),
        b.vcomp (schemeStackMap G.ι) =
          (D₁.zero.openComplement D₁.total).2.left.vcomp D₁.parameter ∧
        IsTwoCartesian D₁.openProjection.left b Z₁.toBase
          (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B))))
    {p : StackOver.Hom Z₁ Z} {m : StackOver.Hom D₁.total D.total}
    (hpar : m.left.vcomp D.parameter = D₁.parameter)
    (hm : Nonempty (@Iso (D₁.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (m.left.vcomp D.projection.left)
      (D₁.projection.left.vcomp p.left)))
    {o : StackOver.Hom (D₁.zero.openComplement D₁.total).1 (D.zero.openComplement D.total).1}
    (ho : Nonempty (@Iso ((D₁.zero.openComplement D₁.total).1.X.toSchPseudofunctor ⟶
        D.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (o.left.vcomp (D.zero.openComplement D.total).2.left)
      ((D₁.zero.openComplement D₁.total).2.left.vcomp m.left))) :
    IsTwoCartesian o.left D₁.openProjection.left D.openProjection.left p.left := by
  obtain ⟨b, hb, hsq⟩ := hopen
  obtain ⟨b₁, hb₁, hsq₁⟩ := hopen₁
  have htop : b₁ = o.left.vcomp b := eq_vcomp_of_restriction
    ((𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)).ι hb hb₁ hpar ho
  have hbase : Z₁.toBase = p.left.vcomp Z.toBase := (Over.w p).symm
  obtain ⟨cell⟩ := nonempty_iso_restriction (P := D.projection.left) (P₁ := D₁.projection.left)
    (p := p.left) ho hm
  rw [D.openProjection_left] at hsq ⊢
  rw [D₁.openProjection_left] at hsq₁ ⊢
  exact isTwoCartesian_paste_cancel_scheme B htop hbase (isTwoCartesian_swap hsq)
    (isTwoCartesian_swap hsq₁) cell

end HodgeAtoms.Stack
