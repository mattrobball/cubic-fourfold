module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_overlap_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_overlap_conormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_invariant_comap_action.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.compare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_trivialization.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The two lines on the quotient are dual to the target ideal and equal to
the marking conormal, respectively, compatibly on overlaps of the chart. -/
abbrev ContactMarkedOverlap {Q : StackInGroupoids.{u}} (N L : StackFiniteLocallyFreeModule Q)
    (y : Q.toSchPseudofunctor.CoGrothendieck) {C : Scheme.{u}} (s : y.base ⟶ C)
    (J : C.IdealSheafData) (A : C.Modules) (m : A ⟶ 𝟙_ C.Modules) : Prop :=
  ∃ (e : 𝟙_ y.base.Modules ≅ (N.pullback y).obj ⊗ (pullback s).obj A)
    (d : (pullback s).obj J.sheaf ≅ (L.pullback y).obj),
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
    ∃ (V : Scheme.{u}) (t : w.base ⟶ V) (p q : V ⟶ C)
      (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s)
      (i : (pullback p).obj A ≅ (pullback q).obj A)
      (l : (pullback p).obj J.sheaf ≅ (pullback q).obj J.sheaf),
      (∀ k : ℕ, Mono ((pullback q).map (J ^ k).sheafι)) ∧
      i.hom ≫ (pullback q).map m ≫ (pullbackObjUnitIso q).hom =
        (pullback p).map m ≫ (pullbackObjUnitIso p).hom ∧
      l.hom ≫ (pullback q).map J.sheafι ≫ (pullbackObjUnitIso q).hom =
        (pullback p).map J.sheafι ≫ (pullbackObjUnitIso p).hom ∧
      (pullbackObjUnitIso a.base).inv ≫ (pullback a.base).map e.hom ≫
        Functor.OplaxMonoidal.δ (pullback a.base) (N.pullback y).obj ((pullback s).obj A) ≫
          ((contactTransIso N a).hom ⊗ₘ (contactAlongMark s t ha hb i).hom) =
      (pullbackObjUnitIso b.base).inv ≫ (pullback b.base).map e.hom ≫
        Functor.OplaxMonoidal.δ (pullback b.base) (N.pullback y).obj ((pullback s).obj A) ≫
          ((contactTransIso N b).hom ⊗ₘ 𝟙 _) ∧
      (pullback a.base).map d.hom ≫ (contactTransIso L a).hom =
        (contactAlongMark s t ha hb l).hom ≫ (pullback b.base).map d.hom ≫ (contactTransIso L b).hom

theorem contact_marked_overlap
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (D : X.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act
      hD.toInvertibleSheaf.dual.obj)
    (hlin : ContactCartierLinearization X.over.hom act D hD lin) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let q := stackActionQuotientForget T X₀.stack X₀.action
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let evQ := stackActionQuotientMap T X₀.stack Z.stack X₀.action Z.action
      (stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n))
    let M := StackOver.ofSlice X₀.stack.val X₀.stack.property.1 X₀.stack.property.2
    ∀ B : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X,
      ContactTargetChart contactTorusTransport X.over hD.toInvertibleSheaf.dual lin B →
    ∀ (u : StackInGroupoids.Hom M.X Q)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X),
      IsTwoCartesian u M.toBase q.left t →
      (∀ (U : Scheme.{0}) (x : U ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
              ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) →
      ContactAtlasLift T X₀.stack X₀.action u →
      ∀ (L : StackFiniteLocallyFreeModule Q),
        IsStableMapQuotientMarkedLine X T hT (n+1) β (𝟙 T) (Fin.last n) L →
      ∀ (k : ℕ) (E : Scheme.{0}) [IsReduced E] (x : M.X.toSchPseudofunctor.obj ⟨op E⟩),
        (∀ t : E,
          let v := x.1
          let m := v.fiber.obj.of.obj
          let H := fun j => HasContactOrderGe m.curve (Fin.last n)
            (m.map ≫ Limits.pullback.fst X.over.hom v.base.hom) D j (eqToHom x.2.symm t)
          (0 < k → H k) ∧ ¬ H (k + 1)) →
      let y := (Pseudofunctor.CoGrothendieck.map u).obj ⟨E, x⟩
      let N := stackFiniteLocallyFree_pullback evQ.left B
      ∃ (P : PointedPrestableFamily E (n+1)) (f : P.total ⟶ X.over.left),
        (∀ z : E, HasContactOrderGe P (Fin.last n) f D k z ∧
          ¬ HasContactOrderGe P (Fin.last n) f D (k+1) z) ∧
        ∀ (Ω : P.total.Opens) (s : E ⟶ Ω.toScheme), s ≫ Ω.ι = P.marking (Fin.last n) →
          ContactMarkedOverlap N L y s ((P.marking (Fin.last n)).ker.comap Ω.ι)
            ((pullback (Ω.ι ≫ f)).obj D.sheaf)
            ((pullback (Ω.ι ≫ f)).map D.sheafι ≫ (pullbackObjUnitIso (Ω.ι ≫ f)).hom) := by
  intro a₀ lifted hT X₀ q Q Z evQ M B hB u t sq ht chart L hL k E red x hx y N
  have ha : ∀ (V : Over S) (g : (yonedaGrp.obj T).obj (op V)),
      D.comap (((TargetPresheafAction.ofModObj T X.over).act V g).hom ≫
        Limits.pullback.fst X.over.hom V.hom) = D.comap (Limits.pullback.fst X.over.hom V.hom) := by
    intro V g
    rw [TargetPresheafAction.ofModObj_act_scalarRestriction_hom T₀ T contactTorusTransport X.over]
    exact contact_invariant_comap_action T₀ X.over D hlin.1 V _
  obtain ⟨r, hr⟩ := contact_unit_section T X₀.stack X₀.action u t sq ht E x
  let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
  let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
  let v := W.obj y
  let z := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj v.base)
    v.base.base r v.fiber
  let χ := (actionQuotientUnderlyingTestMarking T X₀.stack X₀.action).val
  have h : v.base.base.left = E :=
    (congrArg Over.left (Functor.congr_obj H.2.property
      ((sliceExtensionTotalComparison H.1).obj y))).trans y.fiber.2
  have order := contact_order_at_section X hT (n+1) β (Fin.last n) D hD ha u chart E x r hr
  obtain ⟨P, f, hP, hf, he⟩ := contact_family_over_test h z.obj.of.obj.curve
    (z.obj.of.obj.map ≫ Limits.pullback.fst X.over.hom v.base.base.hom) (Fin.last n) D k (by
      intro c
      obtain ⟨hk, hn⟩ := hx (χ.hom.app y c)
      refine ⟨?_, fun hh => hn ((order (k+1) c).mp hh)⟩
      by_cases pos : 0 < k
      · exact (order k c).mpr (hk pos)
      rw [Nat.eq_zero_of_not_pos pos, HasContactOrderGe_def]
      refine ⟨⊤, Set.subset_univ _, fun U _ => ?_⟩
      simp [Scheme.IdealSheafData.ideal_pow])
  refine ⟨P, f, he, ?_⟩
  intro Ω s hs
  obtain ⟨e, target⟩ := contact_overlap_pairing X act n β D hD lin hlin B hB y r hr P f hP hf Ω s hs
  obtain ⟨d, curve⟩ := contact_overlap_conormal X act n β L hL y r hr P f hP hf Ω s hs
  refine ⟨e, d, ?_⟩
  intro w a b
  obtain ⟨V, v', p, q', h₁, h₂, l, hm, hl, change, line⟩ := curve w a b
  obtain ⟨i, hi, pair⟩ := target w a b V v' p q' h₁ h₂ change
  exact ⟨V, v', p, q', h₁, h₂, i, l, hm, hi, hl, pair, line⟩

end HodgeAtoms
