module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_order_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_fixed_divisor_word

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_curve_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_action_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_field_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_subscheme_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_pullback_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_invariant_comap_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

theorem contact_chart_stabilizer
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (D : X.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hfix : ∃ (Y : Over S) (j : Y ⟶ X.over), IsClosedImmersion j.left ∧ j.left.ker = D ∧
      letI := act
      letI := ModObj.trivialAction (T₀).X Y
      IsModHom (T₀).X j) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let q := stackActionQuotientForget T X₀.stack X₀.action
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let M := StackOver.ofSlice X₀.stack.val X₀.stack.property.1 X₀.stack.property.2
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
    ∀ (E : Type) [Field E] [IsAlgClosed E]
      (x : M.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of E))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map u).obj ⟨Spec (CommRingCat.of E), x⟩
      (∀ j : ℕ, 0 < j → ∀ c : Spec (CommRingCat.of E),
        HasContactOrderGe x.1.fiber.obj.of.obj.curve (Fin.last n)
          (x.1.fiber.obj.of.obj.map ≫ pullback.fst X.over.hom x.1.base.hom) D j (eqToHom x.2.symm c)) →
      ∀ a : y ⟶ y, a.base = 𝟙 _ →
        ∃ (r : E) (k : ℕ), k ≠ 0 ∧ r ^ k = 1 ∧
          ∀ v, L.carrier.val.map a.op v = specSectionScalar (Q := Q) y.fiber r • v := by
  intro a₀ lifted hT X₀ q Q M u t sq ht chart L hL E _ _ x y hx a ha
  obtain ⟨hd, hinv⟩ := contact_subscheme_fixed T₀ T contactTorusTransport X.over D hfix
  let U := Spec (CommRingCat.of E)
  obtain ⟨r, hr⟩ := contact_unit_section T X₀.stack X₀.action u t sq ht U x
  let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
  let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
  let v := W.obj y
  let z := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj v.base)
    v.base.base r v.fiber
  let χ := (actionQuotientUnderlyingTestMarking T X₀.stack X₀.action).val
  have h : v.base.base.left = U :=
    (congrArg Over.left (Functor.congr_obj H.2.property
      ((sliceExtensionTotalComparison H.1).obj y))).trans y.fiber.2
  have order := contact_order_at_section X hT (n+1) β (Fin.last n) D hD
    (contact_invariant_comap_action T X.over D hinv) u chart U x r hr
  have hs : PrestableMap.IsStableMap z.obj.of.obj :=
    degreeStableMapProperty_stable (Y := X) (β := β) z.property
  obtain ⟨k,ξ,hξ,hP,hf,hi⟩ := contact_field_model X.over (Fin.last n) D hD h v.base.base.hom
    z.obj hs (fun j hj c => (order j c).mpr (hx j hj (χ.hom.app y c)))
  let P := ξ.of.obj.curve
  let f := ξ.of.obj.map ≫ pullback.fst X.over.hom k
  obtain ⟨hG,hS,hC,d,i,b,N,hc,hslice,⟨iso⟩,hN,⟨eL⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff X T hT (n+1) β (𝟙 T) (Fin.last n) L).mp hL
  let B := Pseudofunctor.CoGrothendieck.map b
  obtain ⟨e,he,me,action⟩ := contact_cocone_family X hT n β hC d b hc i hslice iso y r hr P f hP hf
  obtain ⟨φ,hφ,hpb,_⟩ := contact_chart_map (B.map a) P e he me P e he me
  have hbase : φ ≫ P.toBase = P.toBase :=
    hpb.w.trans ((congrArg (P.toBase ≫ ·) ha).trans (Category.comp_id _))
  have changeMap := action y a (𝟙 y) P e he φ (𝟙 P.total) hφ (contact_chart_unit (Q := Q) b y P e)
  obtain ⟨_,_,g,_,_,_,_,_,π,v',hπ,hu,hv,hw⟩ := changeMap
  rw [Category.id_comp] at hw
  obtain ⟨g',hg⟩ := contact_action_comparison T X.over k P (Fin.last n) ξ.of.obj.map
    ξ.of.obj.w φ hbase π hπ (χ.inv.app y ≫ g.left) v' hu hv hw
  obtain ⟨l,j,hj,hl,hw'⟩ := contact_curve_scalar T X.over D hd k ξ hξ (Fin.last n)
    hi hG hS N hN (B.obj y).fiber e he me (B.map a) ha φ hφ g' hg
  exact ⟨l,j,hj,hl,contact_pullback_scalar (Q := Q)
    (Y := ⟨markedCurveStack (n+1),hG,hS⟩) b L N eL y.fiber a l hw'⟩

end HodgeAtoms
