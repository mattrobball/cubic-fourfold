module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.comparisons_total
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (ι map)
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
open CotangentLocal

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y W ρ pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) 
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D) 
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    (hn : ∀ z, (n.obj z).base ≅ E.obj ((map π).obj z))
    (b : ∀ w, (n.obj ((map q).obj w)).base ≅ E.obj ((map u).obj ((map ρ).obj w)))
    (R : D ⥤ P.CoGrothendieck)
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (d₀ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj ((map q).obj w)
      letI := L.monoidal y.base
      n.obj ((map q).obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The origin comparisons with a shared unit section lift along
a fully faithful model, allowing arbitrary projection isomorphisms. -/
theorem chartSharedOriginImage [n.Full] [n.Faithful]
    (hb : ∀ w, (b w).hom = (hn ((map q).obj w)).hom ≫ E.map
      ((ι X.toSchPseudofunctor w.base).map (onTest(o,w.base) w.fiber)))
    (ζ : map A.zeroSection ⋙ n ≅ E ⋙ R)
    (hζ : ∀ z, HEq (c₀ z).hom (ζ.hom.app ((map π).obj z) ≫ R.map ((hn z).inv)))
    (δ : map B.zeroSection ⋙ map q ⋙ n ≅ map u ⋙ E ⋙ R)
    (hδ : ∀ w, HEq (d₀ w).hom (δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv))
    (hR : ∀ y : D, letI := L.monoidal y; R.obj y = (⟨y, 𝟙_ (P.obj ⟨op y⟩)⟩ : P.CoGrothendieck))
    : ∃ β : B.zeroSection ≫ q ≅ u ≫ A.zeroSection,
      ∀ (T : Scheme.{0}) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
        n.map ((ι Z.toSchPseudofunctor T).map (onTest(β,T) (atTest(ρ,T).obj x))) =
          (d₀ ⟨T,x⟩).hom ≫ (c₀ ((map q).obj ⟨T,x⟩)).inv ≫
            n.map ((ι Z.toSchPseudofunctor T).map
              (atTest(A.zeroSection,T).map (onTest(o,T) x))) := by
  obtain ⟨e, he⟩ : ∃ e : map (B.zeroSection ≫ q) ⋙ n ≅ map (u ≫ A.zeroSection) ⋙ n,
      ∀ x, e.hom.app x =
        n.map ((Pseudofunctor.CoGrothendieck.mapCompIso B.zeroSection q).hom.app x) ≫
          δ.hom.app x ≫ ζ.inv.app ((map u).obj x) ≫
          n.map ((Pseudofunctor.CoGrothendieck.mapCompIso u A.zeroSection).inv.app x) :=
    ⟨Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso B.zeroSection q) n ≪≫ δ ≪≫
      Functor.isoWhiskerLeft (map u) ζ.symm ≪≫
      Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso u A.zeroSection).symm n,
      fun x => by
        simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
          Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Iso.symm_hom]⟩
  obtain ⟨β, hβ⟩ := chartLiftOrigin (U := Y) (Z := Z) n e
  refine ⟨β, ?_⟩
  intro T x
  let w : W.toSchPseudofunctor.CoGrothendieck := ⟨T,x⟩
  refine (hβ T (atTest(ρ,T).obj x)).trans ?_
  let y := (map ρ).obj w
  let z := (map q).obj w
  let l := (ι X.toSchPseudofunctor w.base).map (onTest(o,w.base) w.fiber)
  have h := chartZeroModelSquare R (E.map l) (hn z)
    (b w) (hb w)
    (hR (n.obj z).base) (d₀ w) (c₀ z) (δ.hom.app y) (ζ.app ((map π).obj z))
    (ζ.app ((map u).obj y)) (n.map ((map A.zeroSection).map l))
    (ζ.hom.naturality l) (hδ w) (hζ z)
  have h₁ : (Pseudofunctor.CoGrothendieck.mapCompIso B.zeroSection q).hom.app y =
      𝟙 ((map q).obj ((map B.zeroSection).obj y)) := by rfl
  have h₂ : (Pseudofunctor.CoGrothendieck.mapCompIso u A.zeroSection).inv.app y =
      𝟙 ((map A.zeroSection).obj ((map u).obj y)) := by rfl
  erw [he ((map ρ).obj w), h₁, h₂, n.map_id, n.map_id, Category.id_comp, Category.comp_id,
    ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  exact h

end HodgeAtoms.Stack
