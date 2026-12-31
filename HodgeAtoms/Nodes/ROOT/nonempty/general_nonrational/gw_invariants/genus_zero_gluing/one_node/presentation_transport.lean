module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map


public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Pseudofunctor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

set_option quotPrecheck false in
/-- The object `x` of the stack `F` over the scheme `T`, in the total category. -/
local notation "at(" F "," T "," x ")" => (Pseudofunctor.CoGrothendieck.ι F T).obj x
set_option quotPrecheck false in
/-- The curve of an object of the stable-map stack. -/
local notation "crv(" z ")" => PointedPrestableFamily.total (PrestableMap.curve
  (ObjectProperty.FullSubcategory.obj (Core.of (Pseudofunctor.CoGrothendieck.fiber
    ((stableMapFamily Y n β).obj z)))))

/-- Naturality of the point assignment follows by factoring through a cartesian lift. -/
theorem presentationPoints_transport {U : SchPseudofunctor.{0}}
    (π : U ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let C := stableMapFamily Y n β
    let tot := CoGrothendieck.map π
    ∀ (pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ ((π).app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m)))),
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : m₁ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₂),
      θ ≫ α₂.hom = α₁.hom ≫ ((π).app ⟨op T⟩).toFunctor.map ψ →
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
        (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂) →
    (∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (m' : M.obj ⟨op T'⟩)
      (u' : U.obj ⟨op T'⟩) (α : m' ≅ ((π).app ⟨op T'⟩).toFunctor.obj u'),
      pt' T (((M.map φ.op.toLoc).toFunctor).obj m')
          (((U.map φ.op.toLoc).toFunctor).obj u')
          (((M.map φ.op.toLoc).toFunctor).mapIso α ≪≫
            (Cat.Hom.toNatIso ((π).naturality φ.op.toLoc)).symm.app u') ≫
        markedMapCurveMap (C.map (Pseudofunctor.CoGrothendieck.cartesianLift m' φ)) =
        φ ≫ pt' T' m' u' α) →
    ∀ {w w' : CoGrothendieck U} (f : w ⟶ w'),
      pt' w.base (tot.obj w).fiber w.fiber (Iso.refl _) ≫ markedMapCurveMap (C.map (tot.map f)) =
      f.base ≫ pt' w'.base (tot.obj w').fiber w'.fiber (Iso.refl _) := by
  intro M C tot pt' Qv Qpull w w' f
  have hf : f = (Pseudofunctor.CoGrothendieck.ι U w.base).map f.fiber ≫
      Pseudofunctor.CoGrothendieck.cartesianLift w'.fiber f.base :=
    Pseudofunctor.CoGrothendieck.eq_ι_map_comp_cartesianLift f
  have factor {V N : SchPseudofunctor.{0}} (ρ : V ⟶ N)
      {T S : Scheme.{0}} (u : V.obj ⟨op S⟩) (f : T ⟶ S) :
      (CoGrothendieck.map ρ).map (CoGrothendieck.cartesianLift u f) =
        (CoGrothendieck.ι N T).map ((Cat.Hom.toNatIso (ρ.naturality f.op.toLoc)).hom.app u) ≫
          CoGrothendieck.cartesianLift ((ρ.app ⟨op S⟩).toFunctor.obj u) f := by
    refine (CoGrothendieck.eq_ι_map_comp_cartesianLift _).trans ?_
    rw [CoGrothendieck.map_map_cartesianLift_fiber]
    rfl
  have hcart := factor π w'.fiber f.base
  have htot : (Pseudofunctor.CoGrothendieck.map π).map f =
      (Pseudofunctor.CoGrothendieck.ι M w.base).map
        (((π).app ⟨op w.base⟩).toFunctor.map f.fiber) ≫
      ((Pseudofunctor.CoGrothendieck.ι M w.base).map
        ((Cat.Hom.toNatIso ((π).naturality f.base.op.toLoc)).hom.app w'.fiber) ≫
      Pseudofunctor.CoGrothendieck.cartesianLift
        (((π).app ⟨op w'.base⟩).toFunctor.obj w'.fiber) f.base) := by
    exact (congrArg (CoGrothendieck.map π).map hf).trans (by
      rw [CategoryTheory.Functor.map_comp, cgMap_ι_map, hcart])
  show pt' w.base ((Pseudofunctor.CoGrothendieck.map π).obj w).fiber w.fiber
      (Iso.refl _) ≫ _ = f.base ≫
    pt' w'.base ((Pseudofunctor.CoGrothendieck.map π).obj w').fiber w'.fiber (Iso.refl _)
  rw [htot, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, markedMapCurveMap_comp,
    markedMapCurveMap_comp]
  simp only [← Category.assoc]
  have step1 := Qv w.base ((Pseudofunctor.CoGrothendieck.map π).obj w).fiber
    (((π).app ⟨op w.base⟩).toFunctor.obj
      (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber))
    (((π).app ⟨op w.base⟩).toFunctor.map f.fiber)
    w.fiber (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber) f.fiber
    (Iso.refl _) (Iso.refl _) (by simp)
  have step2 := Qv w.base
    (((π).app ⟨op w.base⟩).toFunctor.obj
      (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber))
    (((M.map f.base.op.toLoc).toFunctor).obj
      (((π).app ⟨op w'.base⟩).toFunctor.obj w'.fiber))
    ((Cat.Hom.toNatIso ((π).naturality f.base.op.toLoc)).hom.app w'.fiber)
    (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber)
    (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber) (𝟙 _)
    (Iso.refl _)
    (((M.map f.base.op.toLoc).toFunctor).mapIso (Iso.refl _) ≪≫
      (Cat.Hom.toNatIso ((π).naturality f.base.op.toLoc)).symm.app w'.fiber) (by simp)
  have step3 := Qpull f.base (((π).app ⟨op w'.base⟩).toFunctor.obj w'.fiber)
    w'.fiber (Iso.refl _)
  rw [step1, step2, step3]
  rfl

end HodgeAtoms
