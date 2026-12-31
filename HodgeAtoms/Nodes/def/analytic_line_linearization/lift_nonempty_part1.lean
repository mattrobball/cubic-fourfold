module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import HodgeAtoms.Nodes.«def».analytic_line_linearization.pullback_generator_multiple
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open Bundle TopologicalSpace Opposite
open scoped MonObj
open scoped Topology

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

noncomputable abbrev analyticLineFrames {Y : Scheme} (L : InvertibleSheaf Y) :=
  TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
noncomputable abbrev analyticLineA {Y : Scheme} (f : Y ⟶ S)
    [algebraicAction : ModObj T (Over.mk f)] :
    (T ⊗ (Over.mk f)).left ⟶ (Over.mk f).left :=
  (ModObj.smul (M := T) (X := (Over.mk f))).left
noncomputable abbrev analyticLineQ {Y : Scheme} (f : Y ⟶ S) :
    (T ⊗ (Over.mk f)).left ⟶ (Over.mk f).left :=
  (snd T (Over.mk f)).left
noncomputable abbrev analyticLineCore {Y : Scheme} (f : Y ⟶ S) (L : InvertibleSheaf Y) :=
  topologicalLineBundleOnPoints (Over.mk f) L.obj (analyticLineFrames L)
noncomputable abbrev analyticLineUOver {Y : Scheme} (f : Y ⟶ S) :
    (Over.mk f) ⟶ T ⊗ (Over.mk f) :=
  (λ_ (Over.mk f)).inv ≫ (η[T] ▷ (Over.mk f))
noncomputable abbrev analyticLineUnitMor {Y : Scheme} (f : Y ⟶ S) : Y ⟶ (T ⊗ (Over.mk f)).left :=
  (analyticLineUOver f).left
noncomputable abbrev analyticLineMOver {Y : Scheme} (f : Y ⟶ S) :
    ((T ⊗ T) ⊗ (Over.mk f)) ⟶ T ⊗ (Over.mk f) :=
  μ[T] ▷ (Over.mk f)
noncomputable abbrev analyticLineBOver {Y : Scheme} (f : Y ⟶ S)
    [algebraicAction : ModObj T (Over.mk f)] :
    ((T ⊗ T) ⊗ (Over.mk f)) ⟶ T ⊗ (Over.mk f) :=
  (α_ T T (Over.mk f)).hom ≫ (T ◁ ModObj.smul (M := T) (X := (Over.mk f)))
noncomputable abbrev analyticLineROver {Y : Scheme} (f : Y ⟶ S) :
    ((T ⊗ T) ⊗ (Over.mk f)) ⟶ T ⊗ (Over.mk f) :=
  (α_ T T (Over.mk f)).hom ≫ snd T (T ⊗ (Over.mk f))
noncomputable abbrev analyticLineM {Y : Scheme} (f : Y ⟶ S) :
    ((T ⊗ T) ⊗ (Over.mk f)).left ⟶ (T ⊗ (Over.mk f)).left :=
  (analyticLineMOver f).left
noncomputable abbrev analyticLineB {Y : Scheme} (f : Y ⟶ S)
    [algebraicAction : ModObj T (Over.mk f)] :
    ((T ⊗ T) ⊗ (Over.mk f)).left ⟶ (T ⊗ (Over.mk f)).left :=
  (analyticLineBOver f).left
noncomputable abbrev analyticLineR {Y : Scheme} (f : Y ⟶ S) :
    ((T ⊗ T) ⊗ (Over.mk f)).left ⟶ (T ⊗ (Over.mk f)).left :=
  (analyticLineROver f).left
noncomputable abbrev analyticLineTPoint (t : ℂˣ) : ComplexPoint T :=
  SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S)) ≫
    ClosedPointAction.pointsEquiv.symm t
noncomputable abbrev analyticLineZPoint {Y : Scheme} (f : Y ⟶ S) (t : ℂˣ)
    (y : ComplexPoint (Over.mk f)) : ComplexPoint (T ⊗ (Over.mk f)) :=
  CartesianMonoidalCategory.lift (analyticLineTPoint t) y
noncomputable abbrev analyticLineWPoint {Y : Scheme} (f : Y ⟶ S) (s t : ℂˣ)
    (y : ComplexPoint (Over.mk f)) : ComplexPoint ((T ⊗ T) ⊗ (Over.mk f)) :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (analyticLineTPoint s) (analyticLineTPoint t)) y
noncomputable abbrev analyticLineEf {Y : Scheme} (f : Y ⟶ S)
    [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y)
    (c : ∀ i j : (analyticLineFrames L).I,
      Γ((T ⊗ (Over.mk f)).left,
        (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓
          (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)ˣ)
    (t : ℂˣ) (y : ComplexPoint (Over.mk f)) : ℂ :=
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk f)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S));
  letI : MulAction ℂˣ (ComplexPoint (Over.mk f)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom;
  (Point.evaluate
    ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
      (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y)))
    ((c ((analyticLineCore f L).indexAt y) ((analyticLineCore f L).indexAt (t • y)) :
      Γ((T ⊗ (Over.mk f)).left,
        (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt y) ⊓
          (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X ((analyticLineCore f L).indexAt (t • y))))) (analyticLineZPoint f t y))⁻¹
noncomputable abbrev analyticLineGenTerm {Y : Scheme} (f : Y ⟶ S)
    [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y)
    (i j k : (analyticLineFrames L).I) {W : ((T ⊗ T) ⊗ (Over.mk f)).left.Opens}
    (hWm : W ≤ (analyticLineM f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X k)) :
    Γ((Scheme.Modules.pullback ((analyticLineM f) ≫ (analyticLineA f))).obj L.obj, W) :=
  ((analyticLineM f) ≫ (analyticLineA f)).pullbackSectionsLE L.obj ((analyticLineFrames L).X k) W
    (hWm.trans (fun x hx => hx.2))
    (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso k))
noncomputable abbrev analyticLineLHScomp {Y : Scheme} (f : Y ⟶ S)
    [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y)
    (linearization : @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj)
    (hmq : (analyticLineM f) ≫ (analyticLineQ f) = (analyticLineR f) ≫ (analyticLineQ f)) :
    (Scheme.Modules.pullback ((analyticLineM f) ≫ (analyticLineA f))).obj L.obj ⟶
      (Scheme.Modules.pullback ((analyticLineR f) ≫ (analyticLineQ f))).obj L.obj :=
  (Scheme.Modules.pullbackComp ((Over.forget S).map (μ[T] ▷ (Over.mk f))) ((Over.forget S).map (ModObj.smul (M := T) (X := (Over.mk f))))).inv.app L.obj ≫
    (Scheme.Modules.pullback ((Over.forget S).map (μ[T] ▷ (Over.mk f)))).map linearization.pullbackIso.hom ≫
    (Scheme.Modules.pullbackComp ((Over.forget S).map (μ[T] ▷ (Over.mk f))) ((Over.forget S).map (snd T (Over.mk f)))).hom.app L.obj ≫
    (Scheme.Modules.pullbackCongr hmq).hom.app L.obj
noncomputable abbrev analyticLineRHScomp {Y : Scheme} (f : Y ⟶ S)
    [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y)
    (linearization : @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj)
    (hma : (analyticLineM f) ≫ (analyticLineA f) = (analyticLineB f) ≫ (analyticLineA f))
    (hbq : (analyticLineB f) ≫ (analyticLineQ f) = (analyticLineR f) ≫ (analyticLineA f))
    (hmq : (analyticLineM f) ≫ (analyticLineQ f) = (analyticLineR f) ≫ (analyticLineQ f)) :
    (Scheme.Modules.pullback ((analyticLineM f) ≫ (analyticLineA f))).obj L.obj ⟶
      (Scheme.Modules.pullback ((analyticLineR f) ≫ (analyticLineQ f))).obj L.obj :=
  (Scheme.Modules.pullbackCongr hma).hom.app L.obj ≫
    (Scheme.Modules.pullbackComp ((Over.forget S).map ((α_ T T (Over.mk f)).hom ≫ (T ◁ ModObj.smul (M := T) (X := (Over.mk f))))) ((Over.forget S).map (ModObj.smul (M := T) (X := (Over.mk f))))).inv.app L.obj ≫
    (Scheme.Modules.pullback ((Over.forget S).map ((α_ T T (Over.mk f)).hom ≫ (T ◁ ModObj.smul (M := T) (X := (Over.mk f)))))).map linearization.pullbackIso.hom ≫
    (Scheme.Modules.pullbackComp ((Over.forget S).map ((α_ T T (Over.mk f)).hom ≫ (T ◁ ModObj.smul (M := T) (X := (Over.mk f))))) ((Over.forget S).map (snd T (Over.mk f)))).hom.app L.obj ≫
    (Scheme.Modules.pullbackCongr hbq).hom.app L.obj ≫
    (Scheme.Modules.pullbackComp ((Over.forget S).map ((α_ T T (Over.mk f)).hom ≫ snd T (T ⊗ (Over.mk f)))) ((Over.forget S).map (ModObj.smul (M := T) (X := (Over.mk f))))).inv.app L.obj ≫
    (Scheme.Modules.pullback ((Over.forget S).map ((α_ T T (Over.mk f)).hom ≫ snd T (T ⊗ (Over.mk f))))).map linearization.pullbackIso.hom ≫
    (Scheme.Modules.pullbackComp ((Over.forget S).map ((α_ T T (Over.mk f)).hom ≫ snd T (T ⊗ (Over.mk f)))) ((Over.forget S).map (snd T (Over.mk f)))).hom.app L.obj

set_option backward.isDefEq.respectTransparency false in
/-- A scalar comparing two multiples of a pulled-back frame generator is unique (step of analytic_line_linearization_nonempty) -/
theorem analyticLineCancel {Y : Scheme} (L : InvertibleSheaf Y) :
     ∀ {Z : Scheme} (g : Z ⟶ Y) {V : Y.Opens}
        (t : SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
        {W : Z.Opens} (hW : W ≤ g ⁻¹ᵁ V) {α β : Γ(Z, W)}
        (h : α • g.pullbackSectionsLE L.obj V W hW
            (Scheme.Modules.trivializationGenerator L.obj t) =
          β • g.pullbackSectionsLE L.obj V W hW
            (Scheme.Modules.trivializationGenerator L.obj t)), α = β 
    := by
  intro Z g V t W hW α β h
  obtain ⟨r, -, huniq⟩ := existsUnique_smul_pullbackSectionsLE_trivializationGenerator g L.obj t hW
    (α • g.pullbackSectionsLE L.obj V W hW (Scheme.Modules.trivializationGenerator L.obj t))
  exact (huniq α rfl).trans (huniq β h).symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the pullback-along-identity identification sends a frame generator to its pullback along the identity (step of analytic_line_linearization_nonempty) -/
theorem analyticLinePidInv {Y : Scheme} (L : InvertibleSheaf Y) :
     ∀ i : (analyticLineFrames L).I,
        ((Scheme.Modules.pullbackId Y).inv.app L.obj).app ((analyticLineFrames L).X i)
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) =
          Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) le_rfl
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) 
    := by
  have hpid_inv : ∀ i : (analyticLineFrames L).I,
      ((Scheme.Modules.pullbackId Y).inv.app L.obj).app ((analyticLineFrames L).X i)
          (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) =
        Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) le_rfl
          (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := by
    intro i
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i))).injective
    calc ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
          (((Scheme.Modules.pullbackId Y).inv.app L.obj).app ((analyticLineFrames L).X i)
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)))
        = (Scheme.Modules.Hom.app (𝟙 L.obj) ((analyticLineFrames L).X i))
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := by
          rw [← CategoryTheory.ConcreteCategory.comp_apply,
            ← Scheme.Modules.Hom.comp_app]
          exact congrArg (fun φ => (Scheme.Modules.Hom.app φ ((analyticLineFrames L).X i)) (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) (Iso.inv_hom_id ((Scheme.Modules.pullbackId Y).app L.obj))
      _ = Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i) := by
          rw [Scheme.Modules.Hom.id_app]; rfl
      _ = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (Scheme.Hom.pullbackSections (𝟙 Y) L.obj ((analyticLineFrames L).X i)
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) :=
          (Scheme.Hom.pullbackSections_id L.obj ((analyticLineFrames L).X i) _).symm
      _ = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) le_rfl
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) :=
          congrArg _ (Scheme.Hom.pullbackSectionsLE_self (𝟙 Y) L.obj ((analyticLineFrames L).X i) _).symm
  intro i
  exact hpid_inv i

set_option backward.isDefEq.respectTransparency false in
/-- The pullback-along-identity identification sends a scalar multiple of a pulled-back frame generator back to the scalar multiple of the generator (step of analytic_line_linearization_nonempty) -/
theorem analyticLinePidHom {Y : Scheme} (L : InvertibleSheaf Y) :
     ∀ (i : (analyticLineFrames L).I) (hproof : (analyticLineFrames L).X i ≤ (𝟙 Y) ⁻¹ᵁ (analyticLineFrames L).X i)
        (α : Γ(Y, (analyticLineFrames L).X i)),
        ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (α • Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) hproof
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) =
          α • Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i) 
    := by
  have hpid_hom : ∀ (i : (analyticLineFrames L).I) (hproof : (analyticLineFrames L).X i ≤ (𝟙 Y) ⁻¹ᵁ (analyticLineFrames L).X i)
      (α : Γ(Y, (analyticLineFrames L).X i)),
      ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
          (α • Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) hproof
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) =
        α • Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i) := by
    intro i hproof α
    rw [Scheme.Modules.Hom.app_smul, Scheme.Hom.pullbackSectionsLE_apply]
    have hmap : ((Scheme.Modules.pullback (𝟙 Y)).obj L.obj).presheaf.map (homOfLE hproof).op
        (Scheme.Hom.pullbackSections (𝟙 Y) L.obj ((analyticLineFrames L).X i)
          (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) =
      Scheme.Hom.pullbackSections (𝟙 Y) L.obj ((analyticLineFrames L).X i)
        (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := by
      have h1 : (homOfLE hproof).op = 𝟙 (Opposite.op ((analyticLineFrames L).X i)) := Subsingleton.elim _ _
      exact CategoryTheory.Functor.map_id_apply _ _ _
    rw [hmap]
    exact congrArg _ (Scheme.Hom.pullbackSections_id L.obj _ _)
  intro i hproof α
  exact hpid_hom i hproof α

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a pulled-back target frame generator to a smaller open (step of analytic_line_linearization_nonempty) -/
theorem analyticLineTargetRestrict {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)] (L : InvertibleSheaf Y) :
     ∀ (i j : (analyticLineFrames L).I) {Z : Scheme} (e : Z ⟶ (T ⊗ (Over.mk f)).left)
        {W : Z.Opens} (hW' : W ≤ e ⁻¹ᵁ ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))
        (hW : W ≤ e ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)),
        e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj) ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W
            hW'
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) le_rfl
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
          e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) 
    := by
  have hLE_restrict : ∀ {Z : Scheme} (e : Z ⟶ (T ⊗ (Over.mk f)).left)
      {Mo : (T ⊗ (Over.mk f)).left.Modules} {Uo Uo' : (T ⊗ (Over.mk f)).left.Opens}
      (hUo' : Uo' ≤ Uo) {W : Z.Opens} (hW : W ≤ e ⁻¹ᵁ Uo') (hW' : W ≤ e ⁻¹ᵁ Uo)
      (s : Γ(Mo, Uo)),
      e.pullbackSectionsLE Mo Uo W hW' s =
        e.pullbackSectionsLE Mo Uo' W hW (Mo.presheaf.map (homOfLE hUo').op s) := by
    intro Z e Mo Uo Uo' hUo' W hW hW' s
    exact (e.pullbackSectionsLE_map Mo Uo W hW' (homOfLE hUo') hW s).symm
  have htarget_restrict : ∀ (i j : (analyticLineFrames L).I) {Z : Scheme} (e : Z ⟶ (T ⊗ (Over.mk f)).left)
      {W : Z.Opens} (hW' : W ≤ e ⁻¹ᵁ ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))
      (hW : W ≤ e ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)),
      e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj) ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W
          hW'
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) le_rfl
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj)
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) := by
    intro i j Z e W hW' hW
    rw [hLE_restrict e inf_le_right hW hW' _]
    congr 1
    rw [Scheme.Hom.pullbackSectionsLE_self]
    exact ((analyticLineA f).pullbackSectionsLE_apply L.obj ((analyticLineFrames L).X j)
      ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right _).symm
  intro i j Z e W hW' hW
  exact htarget_restrict i j e hW' hW

set_option backward.isDefEq.respectTransparency false in
/-- The linearization sends a pulled-back target frame generator to a unit multiple of the pulled-back source frame generator (step of analytic_line_linearization_nonempty) -/
theorem analyticLineUnitExists {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
    (L : InvertibleSheaf Y)
    (linearization :
      @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj) :
     ∀ i j : (analyticLineFrames L).I, ∃ u : Γ((T ⊗ (Over.mk f)).left,
          (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)ˣ,
        linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
          (u : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)) •
            (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) 
    := by
  have hc : ∀ i j : (analyticLineFrames L).I, ∃ u : Γ((T ⊗ (Over.mk f)).left,
        (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)ˣ,
      linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        (u : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)) •
          (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := by
    intro i j
    set Uij := (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j with hUij
    obtain ⟨r', hr', -⟩ := existsUnique_smul_pullbackSectionsLE_trivializationGenerator
      (analyticLineQ f) L.obj ((analyticLineFrames L).iso i) (inf_le_left : Uij ≤ _)
      (linearization.pullbackIso.hom.app Uij
        ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) Uij inf_le_right
          (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))))
    obtain ⟨s', hs', -⟩ := existsUnique_smul_pullbackSectionsLE_trivializationGenerator
      (analyticLineA f) L.obj ((analyticLineFrames L).iso j) (inf_le_right : Uij ≤ _)
      (linearization.pullbackIso.inv.app Uij
        ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) Uij inf_le_left
          (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))))
    obtain ⟨u1, -, huniq⟩ := existsUnique_smul_pullbackSectionsLE_trivializationGenerator
      (analyticLineA f) L.obj ((analyticLineFrames L).iso j) (inf_le_right : Uij ≤ _)
      ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) Uij inf_le_right
        (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j)))
    have step1 : linearization.pullbackIso.inv.app Uij
          (linearization.pullbackIso.hom.app Uij
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) Uij inf_le_right
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j)))) =
        (analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) Uij inf_le_right
          (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j)) := by
      rw [← CategoryTheory.ConcreteCategory.comp_apply,
        ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
        Scheme.Modules.Hom.id_app]
      rfl
    have hrs' : r' * s' = 1 := by
      have h1 : r' * s' = u1 := by
        apply huniq
        calc (analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) Uij inf_le_right
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))
            = linearization.pullbackIso.inv.app Uij
                (linearization.pullbackIso.hom.app Uij
                  ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) Uij inf_le_right
                    (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j)))) :=
            step1.symm
          _ = linearization.pullbackIso.inv.app Uij
                (r' • (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) Uij inf_le_left
                  (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) :=
            congrArg _ hr'
          _ = r' • linearization.pullbackIso.inv.app Uij
                ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) Uij inf_le_left
                  (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) :=
            Scheme.Modules.Hom.app_smul _ _ _
          _ = r' • (s' • (analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) Uij inf_le_right
                (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) :=
            congrArg _ hs'
          _ = (r' * s') • (analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) Uij inf_le_right
                (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j)) :=
            smul_smul _ _ _
      have h2 : (1 : Γ((T ⊗ (Over.mk f)).left, Uij)) = u1 := by
        apply huniq
        exact (one_smul _ _).symm
      exact h1.trans h2.symm
    exact ⟨⟨r', s', hrs', by rw [mul_comm]; exact hrs'⟩, hr'⟩
  intro i j
  exact hc i j

set_option backward.isDefEq.respectTransparency false in
/-- Pulling the linearization image of a target frame generator back along a morphism gives the evaluated unit times the pulled-back source frame generator (step of analytic_line_linearization_nonempty) -/
theorem analyticLineImgGen {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
    (L : InvertibleSheaf Y)
    (linearization :
      @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj)
    (c : ∀ i j : (analyticLineFrames L).I, Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)ˣ)
    (hc :    ∀ i j : (analyticLineFrames L).I, 
      linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) •
          (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) ) :
     ∀ (i j : (analyticLineFrames L).I) {Z : Scheme} (e : Z ⟶ (T ⊗ (Over.mk f)).left)
        {W : Z.Opens} (hW : W ≤ e ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)),
        e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
            (linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
              ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
                ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
                (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j)))) =
          (e.appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
              ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))) •
            e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
              ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
                ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
                (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) 
    := by
  have hcs :   ∀ i j : (analyticLineFrames L).I, 
      linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) •
          (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))  := fun i j => hc i j
  have himg_gen : ∀ (i j : (analyticLineFrames L).I) {Z : Scheme} (e : Z ⟶ (T ⊗ (Over.mk f)).left)
      {W : Z.Opens} (hW : W ≤ e ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)),
      e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
          (linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j)))) =
        (e.appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
            ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)))) •
          e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
            ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) := by
    intro i j Z e W hW
    rw [hcs i j]
    simp only [map_smulₛₗ]
  intro i j Z e W hW
  exact himg_gen i j e hW

set_option backward.isDefEq.respectTransparency false in
/-- The unit of the linearization, evaluated in frames, says the pulled-back unit restricts to one (step of analytic_line_linearization_nonempty) -/
theorem analyticLineUnitLaw {Y : Scheme} (f : Y ⟶ S) [algebraicAction : ModObj T (Over.mk f)]
    (L : InvertibleSheaf Y)
    (linearization :
      @CoherentLinearizationGeneral S T inferInstance Y f algebraicAction L.obj)
    (c : ∀ i j : (analyticLineFrames L).I, Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)ˣ)
    (hc :    ∀ i j : (analyticLineFrames L).I, 
      linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) •
          (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) ) :
     ∀ (i : (analyticLineFrames L).I)
        (hle : (analyticLineFrames L).X i ≤ (analyticLineUnitMor f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i)),
        (analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i) ((analyticLineFrames L).X i) hle
          ((c i i : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i))) = 1 
    := by
  have hcs :   ∀ i j : (analyticLineFrames L).I, 
      linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        ((c i j : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))) •
          (analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_left
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))  := fun i j => hc i j
  have hpid_inv : ∀ i : (analyticLineFrames L).I,
      ((Scheme.Modules.pullbackId Y).inv.app L.obj).app ((analyticLineFrames L).X i)
          (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) =
        Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) le_rfl
          (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := fun i => analyticLinePidInv L i
  have hpid_hom : ∀ (i : (analyticLineFrames L).I) (hproof : (analyticLineFrames L).X i ≤ (𝟙 Y) ⁻¹ᵁ (analyticLineFrames L).X i)
      (α : Γ(Y, (analyticLineFrames L).X i)),
      ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
          (α • Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) hproof
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) =
        α • Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i) := fun i hproof α => analyticLinePidHom L i hproof α
  have htarget_restrict : ∀ (i j : (analyticLineFrames L).I) {Z : Scheme} (e : Z ⟶ (T ⊗ (Over.mk f)).left)
      {W : Z.Opens} (hW' : W ≤ e ⁻¹ᵁ ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j))
      (hW : W ≤ e ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j)),
      e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj) ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W
          hW'
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j) ((analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) le_rfl
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) =
        e.pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj)
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) W hW
          ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X j)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X j) inf_le_right
            (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso j))) := fun i j {Z} e {W} hW' hW => analyticLineTargetRestrict f L i j e hW' hW
  have hua : (analyticLineUnitMor f) ≫ (analyticLineA f) = 𝟙 Y := by
    simp only [analyticLineUnitMor, analyticLineUOver, analyticLineA,
      ← CategoryTheory.Over.comp_left, CategoryTheory.Category.assoc]
    show Over.Hom.left ((λ_ (Over.mk f)).inv ≫ ((η[T] ▷ (Over.mk f)) ≫ ModObj.smul (M := T) (X := (Over.mk f)))) = Over.Hom.left (𝟙 (Over.mk f))
    apply congrArg Over.Hom.left
    simp only [CategoryTheory.Category.assoc, ModObj.one_smul_self, CategoryTheory.Iso.inv_hom_id]
  have huq : (analyticLineUnitMor f) ≫ (analyticLineQ f) = 𝟙 Y := by
    simp only [analyticLineUnitMor, analyticLineUOver, analyticLineQ,
      ← CategoryTheory.Over.comp_left, CategoryTheory.Category.assoc]
    show Over.Hom.left ((λ_ (Over.mk f)).inv ≫ ((η[T] ▷ (Over.mk f)) ≫ snd T (Over.mk f))) = Over.Hom.left (𝟙 (Over.mk f))
    apply congrArg Over.Hom.left
    simp only [CategoryTheory.Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
  have hunit_eq : (Scheme.Modules.pullbackId Y).inv.app L.obj ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app L.obj ≫
        (Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineA f)).inv.app L.obj ≫
        (Scheme.Modules.pullback (analyticLineUnitMor f)).map linearization.pullbackIso.hom ≫
        (Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineQ f)).hom.app L.obj ≫
        (Scheme.Modules.pullbackCongr huq).hom.app L.obj ≫
        (Scheme.Modules.pullbackId Y).hom.app L.obj = 𝟙 L.obj :=
    linearization.unit
  have hunit_c : ∀ (i : (analyticLineFrames L).I)
      (hle : (analyticLineFrames L).X i ≤ (analyticLineUnitMor f) ⁻¹ᵁ ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i)),
      (analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i) ((analyticLineFrames L).X i) hle
        ((c i i : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i))) = 1 := by
    intro i hle
    have himg : (analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
          ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i) ((analyticLineFrames L).X i) hle
          (linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i)
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i) inf_le_right
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)))) =
        ((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i) ((analyticLineFrames L).X i) hle
            ((c i i : Γ((T ⊗ (Over.mk f)).left, (analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i)))) •
          (analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
            ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i) ((analyticLineFrames L).X i) hle
            ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i)
              ((analyticLineQ f) ⁻¹ᵁ (analyticLineFrames L).X i ⊓ (analyticLineA f) ⁻¹ᵁ (analyticLineFrames L).X i) inf_le_left
              (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) := by
      rw [hcs i i]
      simp only [map_smulₛₗ]
    have happ : ((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) •
        (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) =
        (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := by
      have h := congrArg (fun φ : L.obj ⟶ L.obj => φ.app ((analyticLineFrames L).X i)
        (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) hunit_eq
      simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, CategoryTheory.ConcreteCategory.id_apply] at h
      have hle' : ((analyticLineFrames L).X i) ≤ (analyticLineUnitMor f) ⁻¹ᵁ ((analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) :=
        hle.trans (fun x hx => hx.2)
      have h1q : ((analyticLineFrames L).X i) ≤ ((analyticLineUnitMor f) ≫ (analyticLineQ f)) ⁻¹ᵁ ((analyticLineFrames L).X i) :=
        hle.trans (Set.preimage_mono inf_le_left)
      have h2p : ((analyticLineFrames L).X i) ≤ ((analyticLineUnitMor f) ≫ (analyticLineA f)) ⁻¹ᵁ ((analyticLineFrames L).X i) :=
        hle'.trans (Set.preimage_mono le_rfl)
      have s1 : ((Scheme.Modules.pullbackCongr hua.symm).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((Scheme.Modules.pullbackId Y).inv.app L.obj).app ((analyticLineFrames L).X i) (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) =
          ((analyticLineUnitMor f) ≫ (analyticLineA f)).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) h2p (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := by
        rw [hpid_inv i]
        exact Scheme.Hom.pullbackSectionsLE_congr (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) le_rfl hua.symm _
      have s2 : ((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineA f)).inv.app L.obj).app ((analyticLineFrames L).X i)
            (((analyticLineUnitMor f) ≫ (analyticLineA f)).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) h2p (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) =
          (analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj)
            ((analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle'
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) le_rfl (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) :=
        Scheme.Hom.pullbackSectionsLE_comp (analyticLineA f) L.obj ((analyticLineFrames L).X i) (analyticLineUnitMor f) ((analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) le_rfl hle' _
      have s3 : (analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj)
            ((analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle'
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) le_rfl (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) =
          (analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj)
            ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle
            ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) inf_le_right (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) :=
        htarget_restrict i i (analyticLineUnitMor f) hle' hle
      have s4 : ((Scheme.Modules.pullback (analyticLineUnitMor f)).map linearization.pullbackIso.hom).app ((analyticLineFrames L).X i)
            ((analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj)
              ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle
              ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) inf_le_right (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)))) =
          (analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
            ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle
            (linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i))
              ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) inf_le_right (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)))) :=
        Scheme.Hom.pullbackSectionsLE_naturality (analyticLineUnitMor f)
          ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj) ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle
          linearization.pullbackIso.hom _
      have s6 : ((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineQ f)).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) •
              (analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
                ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle
                ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) inf_le_left (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)))) =
          ((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) •
            ((analyticLineUnitMor f) ≫ (analyticLineQ f)).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) h1q (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) :=
        (Scheme.Modules.Hom.app_smul _ _ _).trans
          (congrArg _ (Scheme.Hom.pullbackSectionsLE_comp_hom (analyticLineQ f) L.obj ((analyticLineFrames L).X i) (analyticLineUnitMor f)
            ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) inf_le_left hle _))
      have s7 : ((Scheme.Modules.pullbackCongr huq).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) •
              ((analyticLineUnitMor f) ≫ (analyticLineQ f)).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) h1q (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) =
          ((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) •
            Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) le_rfl (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) :=
        (Scheme.Modules.Hom.app_smul _ _ _).trans
          (congrArg _ (Scheme.Hom.pullbackSectionsLE_congr ((analyticLineUnitMor f) ≫ (analyticLineQ f)) L.obj
            ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) h1q huq _))
      calc ((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) • (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))
        = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) •
              Scheme.Hom.pullbackSectionsLE (𝟙 Y) L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) le_rfl (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))) :=
          (hpid_hom i le_rfl _).symm
      _ = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((Scheme.Modules.pullbackCongr huq).hom.app L.obj).app ((analyticLineFrames L).X i)
              (((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) •
                ((analyticLineUnitMor f) ≫ (analyticLineQ f)).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) h1q (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)))) := by
          rw [← s7]
      _ = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((Scheme.Modules.pullbackCongr huq).hom.app L.obj).app ((analyticLineFrames L).X i)
              (((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineQ f)).hom.app L.obj).app ((analyticLineFrames L).X i)
                (((analyticLineUnitMor f).appLE ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle ((c i i : Γ((T ⊗ (Over.mk f)).left, ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)))))) •
                  (analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
                    ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle
                    ((analyticLineQ f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) inf_le_left (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)))))) := by
          rw [← s6]
      _ = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((Scheme.Modules.pullbackCongr huq).hom.app L.obj).app ((analyticLineFrames L).X i)
              (((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineQ f)).hom.app L.obj).app ((analyticLineFrames L).X i)
                ((analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineQ f)).obj L.obj)
                  ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle
                  (linearization.pullbackIso.hom.app ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i))
                    ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) inf_le_right (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))))))) := by
          rw [← himg]
      _ = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((Scheme.Modules.pullbackCongr huq).hom.app L.obj).app ((analyticLineFrames L).X i)
              (((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineQ f)).hom.app L.obj).app ((analyticLineFrames L).X i)
                (((Scheme.Modules.pullback (analyticLineUnitMor f)).map linearization.pullbackIso.hom).app ((analyticLineFrames L).X i)
                  ((analyticLineUnitMor f).pullbackSectionsLE ((Scheme.Modules.pullback (analyticLineA f)).obj L.obj)
                    ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) ((analyticLineFrames L).X i) hle
                    ((analyticLineA f).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineQ f) ⁻¹ᵁ ((analyticLineFrames L).X i) ⊓ (analyticLineA f) ⁻¹ᵁ ((analyticLineFrames L).X i)) inf_le_right (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))))))) := by
          rw [← s4]
      _ = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((Scheme.Modules.pullbackCongr huq).hom.app L.obj).app ((analyticLineFrames L).X i)
              (((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineQ f)).hom.app L.obj).app ((analyticLineFrames L).X i)
                (((Scheme.Modules.pullback (analyticLineUnitMor f)).map linearization.pullbackIso.hom).app ((analyticLineFrames L).X i)
                  (((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineA f)).inv.app L.obj).app ((analyticLineFrames L).X i)
                    (((analyticLineUnitMor f) ≫ (analyticLineA f)).pullbackSectionsLE L.obj ((analyticLineFrames L).X i) ((analyticLineFrames L).X i) h2p (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i))))))) := by
          rw [← s3, ← s2]
      _ = ((Scheme.Modules.pullbackId Y).hom.app L.obj).app ((analyticLineFrames L).X i)
            (((Scheme.Modules.pullbackCongr huq).hom.app L.obj).app ((analyticLineFrames L).X i)
              (((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineQ f)).hom.app L.obj).app ((analyticLineFrames L).X i)
                (((Scheme.Modules.pullback (analyticLineUnitMor f)).map linearization.pullbackIso.hom).app ((analyticLineFrames L).X i)
                  (((Scheme.Modules.pullbackComp (analyticLineUnitMor f) (analyticLineA f)).inv.app L.obj).app ((analyticLineFrames L).X i)
                    (((Scheme.Modules.pullbackCongr hua.symm).hom.app L.obj).app ((analyticLineFrames L).X i)
                      (((Scheme.Modules.pullbackId Y).inv.app L.obj).app ((analyticLineFrames L).X i) (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)))))))) := by
          rw [← s1]
      _ = (Scheme.Modules.trivializationGenerator L.obj ((analyticLineFrames L).iso i)) := h
    have h2 := congrArg (Scheme.Modules.trivializationCoordinate L.obj ((analyticLineFrames L).iso i)
      (𝟙 ((analyticLineFrames L).X i))) happ
    simp only [LinearEquiv.map_smul,
      Scheme.Modules.trivializationCoordinate_trivializationGenerator,
      smul_eq_mul, mul_one] at h2
    exact h2
  intro i hle
  exact hunit_c i hle


end HodgeAtoms
