module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import TauCeti.Examples.AlgebraicGeometry.AlgebraicSpace.Presentation
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.StacksBridge

universe u

namespace HodgeAtoms.Stack

/-- If the restriction of an algebraic space `X` over `Spec K` to a big fppf site containing
`Spec K` and the scheme of an étale presentation of `X` is representable by a scheme, then `X`
itself is represented by that scheme over `Spec K`. -/
@[blueprint "def.stack_layer.users.prestable_curves.whole_fiber_of_restriction_representable"]
theorem wholeFiber_exists_of_isRepresentable_restriction
    (K : Type u) [Field K]
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X)
    (q : X ⟶ yoneda.obj (Spec (CommRingCat.of K)))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (π : EtalePresentation X) (hπ : B.Contains π.U)
    (hrep : (spaceRestriction B (Spec (CommRingCat.of K)) hS X q).toFunctor.IsRepresentable) :
    ∃ (D : Scheme.{u}) (r : D ⟶ Spec (CommRingCat.of K)) (e : yoneda.obj D ≅ X),
      e.hom ≫ q = yoneda.map r := by
  classical
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  obtain ⟨T, hT⟩ := hrep.has_representation
  obtain ⟨rep⟩ := hT
  let D : Scheme.{u} := T.left.obj
  let r : D ⟶ S := B.inclusion.map T.hom
  have hD : B.Contains D := T.left.property
  let ι : Stacks.AlgebraicGeometry.BigFppfOver B S hS ⥤ Scheme.{u} := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let RD := (spaceRestriction B S hS (yoneda.obj D) (yoneda.map r)).toFunctor
  let RX := (spaceRestriction B S hS X q).toFunctor
  let eRep : yoneda.obj T ≅ RX := Functor.RepresentableBy.toIso rep
  -- The restriction of h_D through h_r is the site-Yoneda of the representing object T.
  have hYon : ∃ e : RD ≅ yoneda.obj T,
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (f : Y.unop ⟶ T), (e.inv.app Y f).1 = ι.map f := by
    classical
    let hmor : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : ι.obj Y ⟶ D),
        x ≫ r = B.inclusion.map Y.hom → (Y ⟶ T) :=
      fun Y x hx => Over.homMk (ObjectProperty.homMk x) (by
        apply B.inclusion.map_injective
        rw [Functor.map_comp]
        exact hx)
    have hmor_map : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : ι.obj Y ⟶ D)
        (hx : x ≫ r = B.inclusion.map Y.hom), ι.map (hmor Y x hx) = x := by
      intro Y x hx
      show B.inclusion.map (hmor Y x hx).left = x
      have hleft : (hmor Y x hx).left = ObjectProperty.homMk x := rfl
      rw [hleft]
      simp
    refine ⟨NatIso.ofComponents (fun Y => {
      hom := ↾fun x => hmor Y.unop x.1
        ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y x.1).1 x.2)
      inv := ↾fun f => ⟨ι.map f, (mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y
          (ι.map f)).2 (by
        show (yoneda.map r).app _ (ι.map f) = B.inclusion.map Y.unop.hom
        change ι.map f ≫ r = B.inclusion.map Y.unop.hom
        have hmap : (ι.map f : ι.obj Y.unop ⟶ D) = B.inclusion.map f.left := rfl
        rw [hmap, ← B.inclusion.map_comp, Over.w f])⟩
      hom_inv_id := by
        ext x
        apply Subtype.ext
        exact hmor_map Y.unop x.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y x.1).1 x.2)
      inv_hom_id := by
        ext f
        apply ι.map_injective
        exact hmor_map Y.unop (ι.map f) (by
          have hmap : (ι.map f : ι.obj Y.unop ⟶ D) = B.inclusion.map f.left := rfl
          rw [hmap, ← B.inclusion.map_comp, Over.w f]) }) ?_, ?_⟩
    · intro Y Z f
      ext x
      apply ι.map_injective
      set a := RD.map f x with ha
      show ι.map (hmor Z.unop a.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Z a.1).1 a.2)) =
        ι.map (f.unop ≫ hmor Y.unop x.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y x.1).1 x.2))
      rw [hmor_map Z.unop a.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Z a.1).1 a.2),
        Functor.map_comp,
        hmor_map Y.unop x.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y x.1).1 x.2)]
      rfl
    · intro _ _
      rfl
  obtain ⟨eYon, -⟩ := hYon
  have hsheafD : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj D) :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology (yoneda.obj D)).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj D))
  let πD : EtalePresentation (yoneda.obj D) :=
    { U := D, a := 𝟙 (yoneda.obj D),
      isEtaleAtlas := TauCeti.SpacePresentationExample.etaleAtlas_id D }
  let g : RD ⟶ RX := eYon.hom ≫ eRep.hom
  let ginv : RX ⟶ RD := eRep.inv ≫ eYon.inv
  obtain ⟨f, ⟨hf_over, hf_app⟩, -⟩ :=
    existsUnique_hom_of_spaceRestriction B S hS hsheafD hX.isSheaf (yoneda.map r) q πD hD g
  obtain ⟨finv, ⟨hfinv_over, hfinv_app⟩, -⟩ :=
    existsUnique_hom_of_spaceRestriction B S hS hX.isSheaf hsheafD q (yoneda.map r) π hπ ginv
  let idRD : RD ⟶ RD := 𝟙 RD
  let idRX : RX ⟶ RX := 𝟙 RX
  let idYD : yoneda.obj D ⟶ yoneda.obj D := 𝟙 (yoneda.obj D)
  let idXnt : X ⟶ X := 𝟙 X
  have hgg : g ≫ ginv = idRD := by
    calc g ≫ ginv
        = eYon.hom ≫ eRep.hom ≫ eRep.inv ≫ eYon.inv := by simp [g, ginv, Category.assoc]
      _ = eYon.hom ≫ eYon.inv := by rw [eRep.hom_inv_id_assoc]
      _ = idRD := eYon.hom_inv_id
  have hgg' : ginv ≫ g = idRX := by
    calc ginv ≫ g
        = eRep.inv ≫ eYon.inv ≫ eYon.hom ≫ eRep.hom := by simp [g, ginv, Category.assoc]
      _ = eRep.inv ≫ eRep.hom := by rw [eYon.inv_hom_id_assoc]
      _ = idRX := eRep.inv_hom_id
  have hunqD := existsUnique_hom_of_spaceRestriction B S hS hsheafD hsheafD
    (yoneda.map r) (yoneda.map r) πD hD idRD
  have hunqX := existsUnique_hom_of_spaceRestriction B S hS hX.isSheaf hX.isSheaf
    q q π hπ idRX
  have hPcompD : (f ≫ finv) ≫ yoneda.map r = yoneda.map r ∧
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (x : RD.obj Y),
        (idRD.app Y x).1 = (f ≫ finv).app (op (ι.obj Y.unop)) x.1 := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, hfinv_over, hf_over]
    · intro Y x
      calc (idRD.app Y x).1
          = ((g ≫ ginv).app Y x).1 := by rw [hgg]
        _ = (ginv.app Y (g.app Y x)).1 := by rw [NatTrans.comp_app_apply]
        _ = finv.app (op (ι.obj Y.unop)) (g.app Y x).1 := hfinv_app Y (g.app Y x)
        _ = finv.app (op (ι.obj Y.unop)) (f.app (op (ι.obj Y.unop)) x.1) := by
            rw [hf_app Y x]
        _ = (f ≫ finv).app (op (ι.obj Y.unop)) x.1 := by rw [NatTrans.comp_app_apply]
  have hPidD : idYD ≫ yoneda.map r = yoneda.map r ∧
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (x : RD.obj Y),
        (idRD.app Y x).1 = idYD.app (op (ι.obj Y.unop)) x.1 := by
    refine ⟨Category.id_comp _, ?_⟩
    intro Y x
    rw [NatTrans.id_app RD Y, NatTrans.id_app (yoneda.obj D) (op (ι.obj Y.unop))]
    rw [ConcreteCategory.id_apply, ConcreteCategory.id_apply]
  have hcompD : f ≫ finv = idYD := hunqD.unique hPcompD hPidD
  have hPcompX : (finv ≫ f) ≫ q = q ∧
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (y : RX.obj Y),
        (idRX.app Y y).1 = (finv ≫ f).app (op (ι.obj Y.unop)) y.1 := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, hf_over, hfinv_over]
    · intro Y y
      calc (idRX.app Y y).1
          = ((ginv ≫ g).app Y y).1 := by rw [hgg']
        _ = (g.app Y (ginv.app Y y)).1 := by rw [NatTrans.comp_app_apply]
        _ = f.app (op (ι.obj Y.unop)) (ginv.app Y y).1 := hf_app Y (ginv.app Y y)
        _ = f.app (op (ι.obj Y.unop)) (finv.app (op (ι.obj Y.unop)) y.1) := by
            rw [hfinv_app Y y]
        _ = (finv ≫ f).app (op (ι.obj Y.unop)) y.1 := by rw [NatTrans.comp_app_apply]
  have hPidX : idXnt ≫ q = q ∧
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (y : RX.obj Y),
        (idRX.app Y y).1 = idXnt.app (op (ι.obj Y.unop)) y.1 := by
    refine ⟨Category.id_comp _, ?_⟩
    intro Y y
    rw [NatTrans.id_app RX Y, NatTrans.id_app X (op (ι.obj Y.unop))]
    rw [ConcreteCategory.id_apply, ConcreteCategory.id_apply]
  have hcompX : finv ≫ f = idXnt := hunqX.unique hPcompX hPidX
  exact ⟨D, r, { hom := f, inv := finv, hom_inv_id := hcompD, inv_hom_id := hcompX }, hf_over⟩

end HodgeAtoms.Stack
