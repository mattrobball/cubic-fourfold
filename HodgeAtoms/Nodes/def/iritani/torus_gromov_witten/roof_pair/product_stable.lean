module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.algebraic_roof_helpers
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.product_open
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.product_stable.complement_dim
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingLemmaFixedPoints
import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The mixed quotient of two free loci by the first torus is a stable pair in every degree in
which the smaller of the two codimensions is large enough. -/
theorem roofProductGoodPair_stable {r t : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d) (b : EdidinGrahamStablePair (K := ℂ) t v' d')
    (φ : G(r) ⟶ G(t))
    (j : ℤ) (hj : d - j < ((min a.codim b.codim : ℕ) : ℤ)) :
    let U := a.pair.torsorObject.E
    let V := b.pair.torsorObject.E
    letI := a.pair.torsorObject.act
    letI := b.pair.torsorObject.act
    let actV := (φ.hom.hom ▷ V) ≫ γ[(G(t)).X,V]
    ∀ (Y : Over a.pair.quotient.left) (cover : U ⊗ V ⟶ (Over.map a.pair.quotient.hom).obj Y),
      IsAlgebraicAssociatedBundle γ[(G(r)).X,U] actV a.pair.torsorObject.π Y cover →
      let W := (Over.map a.pair.quotient.hom).obj Y
      IsSeparated W.hom → LocallyOfFiniteType W.hom → QuasiCompact W.hom →
      ∃ (c : EdidinGrahamStablePair (K := ℂ) r j d)
        (e : c.pair.quotient ≅ W) (l : c.pair.torsorObject.E ≅ U ⊗ V),
        c.pair.dimension = a.pair.dimension + b.pair.dimension ∧
        l.hom ≫ cover = c.pair.torsorObject.π ≫ e.hom ∧
        c.pair.torsorObject.act.smul ≫ l.hom = (G(r)).X ◁ l.hom ≫
          lift ((G(r)).X ◁ fst U V ≫ γ[(G(r)).X,U]) ((G(r)).X ◁ snd U V ≫ actV) := by
  intro U V actV Y cover hY W hsep hft hqc
  let := a.pair.action
  let := b.pair.action
  let := a.pair.torsorObject.act
  let := b.pair.torsorObject.act
  let Z : Over S := Over.mk (AffineSpace (ULift (Fin b.pair.dimension)) S ↘ S)
  let : ModObj (G(r)).X b.pair.openTorsor.E := Mod.scalarRestriction φ.hom.hom V
  let : ModObj (G(r)).X (Over.mk (AffineSpace (ULift (Fin b.pair.dimension)) S ↘ S)) := Mod.scalarRestriction φ.hom.hom Z
  have : IsModHom (G(r)).X a.pair.openTorsor.eps := a.pair.openTorsor.isEquivariant
  have : IsModHom (G(t)).X b.pair.openTorsor.eps := b.pair.openTorsor.isEquivariant
  have : IsModHom (G(r)).X b.pair.openTorsor.eps :=
    Mod.scalarRestriction_hom φ.hom.hom V Z b.pair.openTorsor.eps
  have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
  have : IsOpenImmersion b.pair.openTorsor.eps.left := b.pair.isOpen
  have : IsFppfGTorsor (G := (G(r)).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have lin := edidinGrahamLinearAction_scalarRestriction G(r) G(t) φ b.pair.dimension
    b.pair.action b.pair.linear
  let j : V ⟶ Z := b.pair.openTorsor.eps
  let : ModObj (G(r)).X V := Mod.scalarRestriction φ.hom.hom V
  have : IsModHom (G(r)).X j := Mod.scalarRestriction_hom φ.hom.hom V Z b.pair.openTorsor.eps
  have : IsOpenImmersion j.left := b.pair.isOpen
  obtain ⟨c,h,ε,hlin,hd,ht,he,ho,e,hε⟩ :=
    roofProductOpenTorsor (G := (G(r)).X) (U := U) (V := V) (π := a.pair.torsorObject.π)
      (Y := Y) (cover := cover) hY a.pair.linear lin a.pair.openTorsor.eps j
  let P : @QuotientStackObj S (G(r)).X _ W _ c :=
    { E := U ⊗ V, π := cover, act := h, isTorsor := ht, eps := ε, isEquivariant := he }
  have he₁ : U.hom ≫ 𝟙 S =
      a.pair.openTorsor.eps.left ≫ ((AffineSpace (ULift (Fin a.pair.dimension)) S) ↘ S) := by
    rw [Category.comp_id]
    exact a.pair.openTorsor.eps.w.symm
  have he₂ : V.hom ≫ 𝟙 S =
      j.left ≫ ((AffineSpace (ULift (Fin b.pair.dimension)) S) ↘ S) := by
    rw [Category.comp_id]
    exact j.w.symm
  have hdimmap := roofProduct_complement_topologicalKrullDim_le
    (f := ((AffineSpace (ULift (Fin a.pair.dimension)) S) ↘ S))
    (g := ((AffineSpace (ULift (Fin b.pair.dimension)) S) ↘ S))
    (le_of_eq (Stacks.AlgebraicGeometry.topologicalKrullDim_affineSpace_fin ℂ _))
    (le_of_eq (Stacks.AlgebraicGeometry.topologicalKrullDim_affineSpace_fin ℂ _))
    a.pair.openTorsor.eps.left j.left U.hom V.hom he₁ he₂ a.pair.codimension b.pair.codimension
  have hdim : topologicalKrullDim
        ((Set.range P.eps.left)ᶜ :
          Set (AffineSpace (ULift (Fin (a.pair.dimension + b.pair.dimension))) S)) +
      ((min a.codim b.codim : ℕ) : WithBot ℕ∞) ≤
        ((a.pair.dimension + b.pair.dimension : ℕ) : WithBot ℕ∞) := by
    have hfun : ∀ {P Q R : Scheme.{0}} (f : P ⟶ Q) (g : Q ⟶ R), ⇑(f ≫ g) = ⇑g ∘ ⇑f :=
      fun f g => funext fun x => Scheme.Hom.comp_apply f g x
    have hr : Set.range ε.left = ⇑e.hom.left ''
        Set.range ⇑(Limits.pullback.map U.hom V.hom
          ((AffineSpace (ULift (Fin a.pair.dimension)) S) ↘ S)
          ((AffineSpace (ULift (Fin b.pair.dimension)) S) ↘ S)
          a.pair.openTorsor.eps.left j.left (𝟙 S) he₁ he₂) := by
      rw [hε, Over.comp_left, Over.tensorHom_left, hfun, Set.range_comp]
      rfl
    have hbij : Function.Bijective ⇑e.hom.left := e.hom.left.homeomorph.bijective
    have hcompl : (Set.range ε.left)ᶜ = ⇑e.hom.left ''
        (Set.range ⇑(Limits.pullback.map U.hom V.hom
          ((AffineSpace (ULift (Fin a.pair.dimension)) S) ↘ S)
          ((AffineSpace (ULift (Fin b.pair.dimension)) S) ↘ S)
          a.pair.openTorsor.eps.left j.left (𝟙 S) he₁ he₂))ᶜ := by
      rw [hr, ← Set.image_compl_eq hbij]
    show topologicalKrullDim ((Set.range ε.left)ᶜ :
        Set (AffineSpace (ULift (Fin (a.pair.dimension + b.pair.dimension))) S)) +
      ((min a.codim b.codim : ℕ) : WithBot ℕ∞) ≤ _
    rw [hcompl]
    exact le_trans (add_le_add (le_of_eq (Stacks.AlgebraicGeometry.ProjectiveSpaceOfModule.topologicalKrullDim_image_homeomorph
      e.hom.left.homeomorph _)) (le_refl _)) hdimmap
  let pair : EdidinGrahamGoodPair (G(r)).X (min a.codim b.codim) := {
    dimension := a.pair.dimension + b.pair.dimension
    action := c
    linear := hlin
    quotient := W
    separated := hsep
    finiteType := hft
    quasiCompact := hqc
    openTorsor := P
    isOpen := ho
    codimension := hdim }
  let _ := pair.action
  have : IsAffine ((G(r)).X).left :=
    inferInstanceAs (IsAffine (TauCeti.DiagonalizableGroup.groupScheme ℂ
      (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin r)))).X.left)
  obtain ⟨classifying, hclassifies⟩ :=
    torsor_classifyingMap_exists (G(r)).X W pair.torsorObject
  refine ⟨{
    codim := min a.codim b.codim
    stableRange := hj
    pair := pair
    classifying := classifying
    classifies := hclassifies
  }, Iso.refl _, Iso.refl _, rfl, ?_, ?_⟩
  · change 𝟙 (U ⊗ V) ≫ cover = cover ≫ 𝟙 W
    rw [Category.id_comp, Category.comp_id]
  · change h.smul ≫ 𝟙 (U ⊗ V) = (G(r)).X ◁ 𝟙 (U ⊗ V) ≫
      lift ((G(r)).X ◁ fst U V ≫ γ[(G(r)).X,U]) ((G(r)).X ◁ snd U V ≫ actV)
    rw [whiskerLeft_id, Category.id_comp, Category.comp_id, hd]
    rfl

end HodgeAtoms.Stack
