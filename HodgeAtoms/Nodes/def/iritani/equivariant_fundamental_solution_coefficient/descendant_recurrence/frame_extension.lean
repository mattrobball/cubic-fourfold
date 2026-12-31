module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.generic_frame_units
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.field_ratio
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {Q : StackInGroupoids.{0}} (L : StackFiniteLocallyFreeModule Q)
local notation "tot" => Q.toSchPseudofunctor.CoGrothendieck
local notation "fib" S:max => Q.toSchPseudofunctor.obj (LocallyDiscrete.mk (op S))
local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "R" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)

set_option backward.isDefEq.respectTransparency false in
/-- Near the generic point of a test scheme a stack line has a frame
whose arbitrary field pullbacks are nonzero. -/
theorem stackLine_open_frame {X : Scheme.{0}} [IsIntegral X] (y : fib X)
    (hL : ∀ t, (L.pullback ⟨X,y⟩).rank t = 1) :
    ∃ (W : X.Opens) (_ : genericPoint X ∈ W) (z : fib W.toScheme)
      (p : (⟨W.toScheme,z⟩ : tot) ⟶ ⟨X,y⟩), p.base = W.ι ∧
      ∃ s : L.carrier.val.obj (op (⟨W.toScheme,z⟩ : tot)),
        ∀ (F : Type) [Field F] (w : fib (pt F))
          (f : (⟨pt F,w⟩ : tot) ⟶ ⟨W.toScheme,z⟩), L.carrier.val.map f.op s ≠ 0 := by
  let Y : tot := ⟨X,y⟩
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (L.pullback Y).obj :=
    (L.pullback Y).isInvertible_iff_forall_rank_eq_one.mpr hL
  obtain ⟨W,_,hw,_,⟨e⟩⟩ := Scheme.Modules.exists_isAffineOpen_mem_trivialization_le
    (L.pullback Y).obj (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  let z := (Q.toSchPseudofunctor.map W.ι.op.toLoc).toFunctor.obj y
  let Z : tot := ⟨W.toScheme,z⟩
  let p : Z ⟶ Y := ⟨W.ι,𝟙 _⟩
  let e' : 𝟙_ Z.base.Modules ≅ (L.pullback Z).obj := e ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback W.ι).app (L.pullback Y).obj ≪≫
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p.base (L.pullback Y)).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree Z.base).ι.mapIso (stackFiniteLocallyFree_trans L p)
  refine ⟨W,hw,z,p,rfl,sectionOfUnitHom' L Z e'.hom,?_⟩
  intro F _ w f
  let A : tot := ⟨pt F,w⟩
  let e'' : 𝟙_ A.base.Modules ≅ (L.pullback A).obj :=
    (Scheme.Modules.pullbackObjUnitIso f.base).symm ≪≫
      (Scheme.Modules.pullback f.base).mapIso e' ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback Z)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree A.base).ι.mapIso (stackFiniteLocallyFree_trans L f)
  have he : L.carrier.val.map f.op (sectionOfUnitHom' L Z e'.hom) =
      sectionOfUnitHom' L A e''.hom := by
    rw [sectionOfUnitHom'_def,sectionOfUnitHom'_def]
    exact stackFiniteLocallyFree_carrier_map_unitHom L f e'.hom
  rw [he]
  exact sectionOfUnitHom'_ne_zero_of_iso L (F := F) A rfl e''

set_option backward.isDefEq.respectTransparency false in
/-- Extend a specified nonzero vector at the generic point of an integral
test scheme to a nowhere vanishing frame on a smaller open. -/
theorem stackLine_extend_generic_frame {X : Scheme.{0}} [IsIntegral X] (y : fib X)
    (hL : ∀ (w : tot) (t : w.base), (L.pullback w).rank t = 1)
    (x : fib (Spec X.functionField)) (g : (⟨Spec X.functionField,x⟩ : tot) ⟶ ⟨X,y⟩)
    (hg : g.base = X.fromSpecStalk (genericPoint X))
    (s : L.carrier.val.obj (op (⟨Spec X.functionField,x⟩ : tot))) (hs : s ≠ 0) :
    ∃ (V : X.Opens) (hv : genericPoint X ∈ V), ∀ (z : fib V.toScheme)
      (p : (⟨V.toScheme,z⟩ : tot) ⟶ ⟨X,y⟩), p.base = V.ι →
      ∃ (b : L.carrier.val.obj (op (⟨V.toScheme,z⟩ : tot)))
        (a : (⟨Spec X.functionField,x⟩ : tot) ⟶ ⟨V.toScheme,z⟩),
        a.base = V.fromSpecStalkOfMem (genericPoint X) hv ∧ L.carrier.val.map a.op b = s ∧
        ∀ (F : Type) [Field F] (w : fib (pt F))
          (f : (⟨pt F,w⟩ : tot) ⟶ ⟨V.toScheme,z⟩), L.carrier.val.map f.op b ≠ 0 := by
  obtain ⟨W,hw,v,q,hq,t,ht⟩ := stackLine_open_frame L y (hL _)
  obtain ⟨δ,hδ,eδ⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid g q
    (W.fromSpecStalkOfMem (genericPoint X) hw) (by rw [hq,hg,Scheme.Opens.fromSpecStalkOfMem_ι])
  obtain ⟨c,hc⟩ := stackLine_field_smul_surjective L (K := X.functionField) x (hL _)
    (L.carrier.val.map δ.op t) (ht X.functionField x δ) s
  dsimp only at hc
  let E := (Scheme.ΓSpecIso X.functionField).symm.commRingCatIsoToRingEquiv
  obtain ⟨r,hr⟩ := E.surjective c
  have hr0 : r ≠ 0 := by
    intro h
    apply hs
    have h0 : c = 0 := hr.symm.trans ((congrArg E h).trans (map_zero E))
    rw [← hc,h0,zero_smul]
  obtain ⟨V,hVW,hv,d,hd,hd'⟩ := exists_unit_generic_restriction W hw r hr0
  refine ⟨V,hv,?_⟩
  intro z p hp
  obtain ⟨a,ha,ea⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid g p
    (V.fromSpecStalkOfMem (genericPoint X) hv) (by rw [hp,hg,Scheme.Opens.fromSpecStalkOfMem_ι])
  obtain ⟨b,hb,eb⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid p q
    (X.homOfLE hVW) (by rw [hq,hp,Scheme.homOfLE_ι])
  have comm : a ≫ b = δ := by
    apply eq_of_comp_eq_of_base_eq _ Q.isGroupoid _ _ q
    · change a.base ≫ b.base = δ.base
      rw [ha,hb,hδ,← cancel_mono W.ι,Category.assoc,Scheme.homOfLE_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι,Scheme.Opens.fromSpecStalkOfMem_ι]
    · rw [Category.assoc,eb,ea,eδ]
  let Z : tot := ⟨V.toScheme,z⟩
  let d' : (R).obj.obj (op Z) := d
  let t' : L.carrier.val.obj (op Z) := L.carrier.val.map b.op t
  refine ⟨d' • t',a,ha,?_,?_⟩
  · have hscalar : (R).obj.map a.op d' = c := by
      change a.base.appTop d = c
      rw [ha,hd']
      exact hr
    have he : L.carrier.val.map a.op t' = L.carrier.val.map δ.op t :=
      (specSectionScalar_map_comp L a b t).trans (by rw [comm])
    rw [L.carrier.val.map_smul,hscalar,he]
    exact hc
  intro F _ w f
  have hu : IsUnit ((R).obj.map f.op d') := (show IsUnit d' from hd).map ((R).obj.map f.op).hom
  intro h
  rw [L.carrier.val.map_smul] at h
  let t₀ : L.carrier.val.obj (op (⟨pt F,w⟩ : tot)) := L.carrier.val.map f.op t'
  have hh : t₀ = 0 := hu.smul_eq_zero.mp h
  exact ht F w (f ≫ b) ((specSectionScalar_map_comp L f b t).symm.trans hh)

end HodgeAtoms.Stack
