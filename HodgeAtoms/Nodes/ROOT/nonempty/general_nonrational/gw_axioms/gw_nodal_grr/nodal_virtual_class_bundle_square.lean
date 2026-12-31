module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.totalMapIso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A section isomorphism carrying the tautological sections on equivalent
cones to each other yields both Cartesian squares needed for transfer. -/
theorem exists_bundleSquare_of_sectionIso
    {B : Scheme.{u}} {W W' : StackOver B} {hW : IsDeligneMumford W.X}
    {hW' : IsDeligneMumford W'.X} {r : ℕ}
    {E : StackFiniteLocallyFreeModule W.X} {E' : StackFiniteLocallyFreeModule W'.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r E)
    (V' : AlgebraicVectorBundleTotalSpaceZeroSection W'.X hW' r E')
    (e : StackOver.Hom W W') (he : e.left.IsFiberwiseEquiv)
    {C C' : StackInGroupoids.{u}} (c : StackInGroupoids.Hom C C') (hc : c.IsFiberwiseEquiv)
    (a : StackInGroupoids.Hom C V.total) (a' : StackInGroupoids.Hom C' V'.total)
    (α : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (map e.left).op ⋙ (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat))
    (η : map a ⋙ map V.proj ⋙ map e.left ≅ map c ⋙ map a' ⋙ map V'.proj)
    (hη : ∀ x, (η.hom.app x).base = 𝟙 _)
    (hs : ∀ x : C.toSchPseudofunctor.CoGrothendieck,
      α.hom.app (op ((map V.proj).obj ((map a).obj x))) (V.universal.1 (op ((map a).obj x))) =
        (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (η.hom.app x).op
          (V'.universal.1 (op ((map a').obj ((map c).obj x))))) :
    ∃ b : StackOver.Hom (bundleTotalSpace hW V) (bundleTotalSpace hW' V'),
      IsTwoCartesian b.left V.proj V'.proj e.left ∧ IsTwoCartesian c a a' b.left := by
  obtain ⟨f, hf, sq, θ, hθ, ht⟩ := exists_bundleTotal_equiv_of_sectionIso V V' e.left he α
  obtain ⟨cell⟩ := sq.twoCell
  have hover : f.vcomp (V'.proj.vcomp W'.toBase) = V.proj.vcomp W.toBase := by
    have h : (f.vcomp V'.proj).vcomp W'.toBase = (V.proj.vcomp e.left).vcomp W'.toBase :=
      hom_schemeStack_eq_of_iso
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cell W'.toBase)
    exact (vcomp_assoc_schemeStack f V'.proj W'.toBase).trans (h.trans
      ((vcomp_assoc_schemeStack V.proj e.left W'.toBase).symm.trans
        (congrArg (fun k => V.proj.vcomp k) (Over.w e))))
  refine ⟨Over.homMk f hover, sq, ?_⟩
  let ρ : map (a.vcomp f) ⋙ map V'.proj ≅ map (c.vcomp a') ⋙ map V'.proj :=
    Functor.isoWhiskerRight (mapCompIso a f) (map V'.proj) ≪≫
      Functor.isoWhiskerLeft (map a) θ ≪≫ η ≪≫
        Functor.isoWhiskerRight (mapCompIso c a').symm (map V'.proj)
  have hρ (x : C.toSchPseudofunctor.CoGrothendieck) :
      ρ.hom.app x = θ.hom.app ((map a).obj x) ≫ η.hom.app x := by
    change (map V'.proj).map (𝟙 _) ≫ θ.hom.app ((map a).obj x) ≫ η.hom.app x ≫
      (map V'.proj).map (𝟙 _) = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    rfl
  have hb (x : C.toSchPseudofunctor.CoGrothendieck) : (ρ.hom.app x).base = 𝟙 _ := by
    rw [hρ]
    change (θ.hom.app ((map a).obj x)).base ≫ (η.hom.app x).base = _
    rw [hθ, hη]
    exact Category.id_comp (𝟙 x.base)
  obtain ⟨iso⟩ := exists_iso_of_bundleTotal_universal_eq hW' E' V'
    (a.vcomp f) (c.vcomp a') ρ hb (fun x => by
      rw [hρ]
      erw [op_comp, CategoryTheory.Functor.map_comp]
      exact (ht ((map a).obj x)).trans (congrArg
        ((E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (θ.hom.app ((map a).obj x)).op) (hs x)))
  refine isTwoCartesian_of_isFiberwiseEquiv hc hf iso.symm.hom.as ?_
  intro U
  simpa only [Pseudofunctor.StrongTrans.isoApp_hom] using
    (Pseudofunctor.StrongTrans.isoApp iso.symm U).isIso_hom

end HodgeAtoms.Stack
