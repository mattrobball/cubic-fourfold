module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Restrict the actual space and its actual map to one bounded absolute site.
The site contains the base and an atlas; no curve property or schematic model is asserted. -/
@[blueprint "bounded_space_model"]
theorem bounded_space_model {T : Scheme.{u}} (X : SchemePresheaf.{u})
    (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T) :
    ∃ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase)
      (T₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (X₀ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase hZ)
      (r : X₀ ⟶ Stacks.AlgebraicGeometry.schemeSpace T₀)
      (eT : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj T₀ ≅ T)
      (eX : X₀.obj ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ X)
      (A : Scheme.{u}) (a₀ : yoneda.obj A ⟶ X) (_ : Spaces.EtaleAtlas a₀),
      B.Contains A ∧
      ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (x : X₀.obj.obj (op V)),
        π.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj V))
            (eX.hom.app (op V) x) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (r.hom.app (op V) x) ≫ eT.hom := by
  classical
  obtain ⟨A, a₀, ha₀⟩ := hX.exists_etaleAtlas
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({Stacks.AlgebraicGeometry.integerBase, T, A} : Set Scheme.{u})
  have hZ : B.Contains Stacks.AlgebraicGeometry.integerBase := hB _ (by simp)
  have hT : B.Contains T := hB _ (by simp)
  have hA : B.Contains A := hB _ (by simp)
  let K := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ
  let q : X ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase :=
    { app := fun V => ↾fun _ => specULiftZIsTerminal.from V.unop
      naturality := by intro V W f; ext x; apply specULiftZIsTerminal.hom_ext }
  let p : EtalePresentation X := ⟨A, a₀, ha₀⟩
  let G := StacksBridge.spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ X q
  have hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase hZ G.toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ X hX q p hA
  have hmem (V : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ)ᵒᵖ) (x : (K.op ⋙ X).obj V) :
      x ∈ G.obj V := by
    rw [StacksBridge.mem_spaceRestriction_iff]
    exact specULiftZIsTerminal.hom_ext _ _
  let eX : G.toFunctor ≅ K.op ⋙ X :=
    { hom := G.ι
      inv :=
        { app := fun V => ↾fun x => ⟨x, hmem V x⟩
          naturality := by intro V W f; ext x; rfl }
      hom_inv_id := by ext V x; rfl
      inv_hom_id := by ext V x; rfl }
  let T₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ := Stacks.AlgebraicGeometry.siteObject B Stacks.AlgebraicGeometry.integerBase hZ hT
    (specULiftZIsTerminal.from T)
  let r : G.toFunctor ⟶ yoneda.obj T₀ :=
    { app := fun V => ↾fun x => Over.homMk
        (ObjectProperty.homMk (π.app (op (K.obj V.unop)) x.1))
        (by apply ObjectProperty.hom_ext; exact specULiftZIsTerminal.hom_ext _ _)
      naturality := by
        intro V W f
        ext x
        apply Over.OverMorphism.ext
        apply ObjectProperty.hom_ext
        exact π.naturality_apply (K.map f.unop).op x.1 }
  refine ⟨B, hZ, T₀, ⟨G.toFunctor, hG⟩, ObjectProperty.homMk r,
    Iso.refl T, eX, A, a₀, ha₀, hA, ?_⟩
  intro V x
  exact (Category.comp_id _).symm

end HodgeAtoms.Stack
