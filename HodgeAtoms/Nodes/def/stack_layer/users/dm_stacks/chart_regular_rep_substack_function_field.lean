module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map.algebraicSpaceStackMap_pt_app

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A regular function on the selected coarse affine open induces compatible maps to the affine
line on any stack chart and any dominant integral scheme chart over that open. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_substack.function_field"]
theorem chartRegularRep_substack_functionField {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    let ASBase : AS.2.2.1 ⟶ B :=
      yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom)
    let ASStack : StackOver B :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ASBase))
    let A1 : StackOver B :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (𝔸(PUnit.{u + 1}; B) ↘ B)))
    let coord : Γ(𝔸(PUnit.{u + 1}; B), ⊤) := AffineSpace.coord B PUnit.unit
    ∀ r : Γ(AS.2.2.1, ⊤),
    ∀ (V : StackOver B) (q : StackOver.Hom V ASStack)
      (T : Scheme.{u}) (i : T ⟶ AS.2.2.1) (_hT : AlgebraicGeometry.IsIntegral T)
      (_hiDom : IsDominant i)
      (tV : StackInGroupoids.Hom (schemeStack T) V.X),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tV.vcomp q.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map i))) →
      ∃ (g : StackOver.Hom V A1) (γ : T ⟶ 𝔸(PUnit.{u + 1}; B)),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tV.vcomp g.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map γ))) ∧
        ∃ (_ : Nonempty T),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (AS.2.2.1.germToFunctionField ⊤ r) =
            T.germToFunctionField ⊤ (γ.appTop coord) := by
  intro AS ASBase ASStack A1 coord r V q T i hT hiDom tV hm
  obtain ⟨m0⟩ := hm
  haveI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  haveI : AlgebraicGeometry.IsIntegral T := hT
  haveI : IsDominant i := hiDom
  set phi : AS.2.2.1 ⟶ 𝔸(PUnit.{u + 1}; B) :=
    AffineSpace.homOfVector ASBase (fun _ => r) with hphi
  have hphi_over : phi ≫ (𝔸(PUnit.{u + 1}; B) ↘ B) = ASBase := by
    rw [hphi]; exact AffineSpace.homOfVector_over ASBase _
  have hphi_coord : phi.appTop coord = r := by
    have e : phi.appTop (AffineSpace.coord B PUnit.unit) = r := by
      rw [hphi]; exact AffineSpace.homOfVector_appTop_coord ASBase _ PUnit.unit
    exact e
  have hpt : ∀ {P Q : Scheme.{u}ᵒᵖ ⥤ Type u} (α : P ⟶ Q) (T' : Scheme.{u})
      (y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj (.mk (op T'))),
      pt Q (((CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} α).app
          (.mk (op T'))).toFunctor.obj y)
        = α.app (op T') (pt P y) := by
    intro P Q α T' y
    exact CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj α y
  set fphi : StackInGroupoids.Hom ASStack.X A1.X :=
    HodgeAtoms.Stack.algebraicSpaceStackMap (AlgSpace.ofScheme.map phi) with hfphi
  have hstr : ∀ (T' : Scheme.{u}) (x : ASStack.X.toSchPseudofunctor.obj (.mk (op T'))),
      A1.str ((fphi.app (.mk (op T'))).toFunctor.obj x) = ASStack.str x := by
    intro T' x
    calc A1.str ((fphi.app (.mk (op T'))).toFunctor.obj x)
        = pt (yoneda.obj B) ((A1.toBase.app (.mk (op T'))).toFunctor.obj
            ((fphi.app (.mk (op T'))).toFunctor.obj x)) := rfl
      _ = (yoneda.map (𝔸(PUnit.{u + 1}; B) ↘ B)).app (op T')
            (pt (yoneda.obj 𝔸(PUnit.{u + 1}; B)) ((fphi.app (.mk (op T'))).toFunctor.obj x)) :=
          hpt _ _ _
      _ = (yoneda.map (𝔸(PUnit.{u + 1}; B) ↘ B)).app (op T')
            ((yoneda.map phi).app (op T') (pt (yoneda.obj AS.2.2.1) x)) :=
          congrArg _ (hpt _ _ _)
      _ = (pt (yoneda.obj AS.2.2.1) x ≫ phi) ≫ (𝔸(PUnit.{u + 1}; B) ↘ B) := rfl
      _ = pt (yoneda.obj AS.2.2.1) x ≫ ASBase := by rw [Category.assoc, hphi_over]
      _ = ASStack.str x := (hpt (yoneda.map ASBase) T' x).symm
  set phiOver : StackOver.Hom ASStack A1 := StackOver.Hom.mk' fphi hstr with hphiOver
  have hphi_left : phiOver.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map phi) := rfl
  set g : StackOver.Hom V A1 := Over.homMk (q.left.vcomp phiOver.left) (by
    have hq : q.left.vcomp ASStack.toBase = V.toBase := Over.w q
    have hp : phiOver.left.vcomp A1.toBase = ASStack.toBase := Over.w phiOver
    have hassoc : (q.left.vcomp phiOver.left).vcomp A1.toBase
        = q.left.vcomp (phiOver.left.vcomp A1.toBase) :=
      Category.assoc q.left phiOver.left A1.toBase
    exact hassoc.trans (by rw [hp]; exact hq)) with hgdef
  set γ : T ⟶ 𝔸(PUnit.{u + 1}; B) := i ≫ phi with hγdef
  have hmod : Pseudofunctor.StrongTrans.Modification (tV.vcomp g.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γ)) := by
    have h1 := (Pseudofunctor.StrongTrans.associator tV q.left phiOver.left).inv.as
    have h2 := (Pseudofunctor.StrongTrans.whiskerRight ⟨m0⟩ phiOver.left).as
    rw [hphi_left] at h2
    have h3 : Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map phi)))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γ)) := by
      rw [hγdef, Functor.map_comp]
      exact (Pseudofunctor.ofPresheafMapComp (yoneda.map i) (yoneda.map phi)).inv.as
    have hgleft : g.left = q.left.vcomp phiOver.left := rfl
    rw [hgleft]
    exact h1.vcomp (h2.vcomp h3)
  have hγcoord : γ.appTop coord = i.appTop r := by
    have e1 : γ.appTop coord = i.appTop (phi.appTop coord) := by
      rw [hγdef, Scheme.Hom.comp_appTop]; rfl
    rw [e1, hphi_coord]
  refine ⟨g, γ, ⟨hmod⟩, ?_, ?_⟩
  · exact inferInstanceAs (Nonempty T)
  · have ha' : (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)
        (AS.2.2.1.germToFunctionField ⊤ r) =
        T.germToFunctionField ⊤ (i.appTop r) := by
      have h2 : (AS.2.2.1.germToFunctionField ⊤ ≫
            AlgebraicGeometry.Scheme.Hom.functionFieldMap i) r =
          (i.app ⊤ ≫ T.germToFunctionField ⊤) r := by
        rw [AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap]
        simp only [TopologicalSpace.Opens.map_top]
      exact h2
    rw [hγcoord]
    exact ha'

end HodgeAtoms.Stack.IntegralSubstack
