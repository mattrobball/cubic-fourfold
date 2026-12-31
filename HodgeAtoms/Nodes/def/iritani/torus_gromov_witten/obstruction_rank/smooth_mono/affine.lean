module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.smooth_mono.derivation_extension
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_values
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import Mathlib.RingTheory.RingHom.Smooth

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Sections of a sheaf of modules on `(ofAlgSpace S)_et` are detected on affine members of a
covering sieve. -/
private theorem algSpaceModule_eq_of_affine_cover {S : AlgSpace.{u}}
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace S).toSchPseudofunctor)))
    {Z : AlgebraicSpaceEtaleObject (ofAlgSpace S).toSchPseudofunctor} (R : Sieve Z)
    (hR : R ∈ etaleTopology (ofAlgSpace S).toSchPseudofunctor Z) (x y : N.val.obj (op Z))
    (h : ∀ ⦃T : AlgebraicSpaceEtaleObject (ofAlgSpace S).toSchPseudofunctor⦄ (k : T ⟶ Z), R k →
      IsAffineEtaleObject T →
        (N.val.map k.op x : N.val.obj (op T)) = (N.val.map k.op y : N.val.obj (op T))) : x = y := by
  let J := etaleTopology (ofAlgSpace S).toSchPseudofunctor
  let R' : Sieve Z := Sieve.generate fun T k => R k ∧ IsAffineEtaleObject T
  have hR' : R' ∈ J Z := by
    refine J.transitive hR R' fun T k hk => ?_
    refine J.superset_covering ?_ (affineEtale_coversByProperty (ofAlgSpace S).toSchPseudofunctor T)
    rintro T' m ⟨T₀, m₁, m₀, hT₀, rfl⟩
    exact ⟨T₀, m₁, m₀ ≫ k, ⟨R.downward_closed hk m₀, hT₀⟩, (Category.assoc _ _ _).symm⟩
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{u + 1})).1 N.isSheaf)
      R' hR').isSeparatedFor
  refine hsep.ext fun T m hm => ?_
  obtain ⟨T₀, m₁, k, ⟨hk, hT₀⟩, rfl⟩ := hm
  change N.val.presheaf.map (m₁ ≫ k).op x = N.val.presheaf.map (m₁ ≫ k).op y
  rw [op_comp, Functor.map_comp]
  exact congrArg (N.val.presheaf.map m₁.op) (h k hk hT₀)

/-- A presheaf derivation on `U_et` (for an affine algebraic space `U` mapping to an affine algebraic
space `W`) vanishes on the structure map of `q' : U_et → W_et` as soon as it vanishes on the
pulled-back global functions of `W` at the terminal object of `U_et`. -/
private theorem affine_derivation_vanish_base {U W : AlgSpace.{u}}
    (hWtop : IsAffineEtaleObject (algSpaceEtaleTop W))
    (m : U ⟶ W) :
    let hU := algebraicSpace_isDeligneMumford U
    let hW := algebraicSpace_isDeligneMumford W
    let gm : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace W) := SpaceMap m
    let q' := inducedEtaleRingedToposMorphism gm hW hU
    ∀ (M : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor)))
      (D : ∀ T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor,
        (structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor).obj.obj (op T) →+
          M.val.obj (op T)),
      (∀ (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor) (a b),
        D T (a * b) = a • D T b + b • D T a) →
      (∀ {T₁ T₂ : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor}
        (f : T₁ ⟶ T₂) (a),
        D T₁ ((structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor).obj.map f.op a) =
          M.val.map f.op (D T₂ a)) →
      ∀ (ptTop : (q'.geometric.L.obj
          ((presheafToSheaf (etaleTopology (ofAlgSpace W).toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj (algSpaceEtaleTop W)))).obj.obj (op (algSpaceEtaleTop U))),
        (∀ r : (structureSheafCommRing (ofAlgSpace W).toSchPseudofunctor).obj.obj
            (op (algSpaceEtaleTop W)),
          D (algSpaceEtaleTop U)
            (cotangentPulledBackRingSections q'.geometric q'.structureMap ptTop r) = 0) →
        ∀ (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
          (x : ((Sheaf.ringedInverseImage q'.geometric).obj
            (structureSheafCommRing (ofAlgSpace W).toSchPseudofunctor)).obj.obj (op T)),
          D T (q'.structureMap.hom.app (op T) x) = 0 := by
  intro hU hW gm q' M D hD_mul hD_map ptTop hTopZero T x
  let OU := structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor
  let OW := structureSheafCommRing (ofAlgSpace W).toSchPseudofunctor
  let JW := etaleTopology (ofAlgSpace W).toSchPseudofunctor
  obtain ⟨S, hS, hloc⟩ := (ringedInverseImage_sections_locally_pulledBack q'.geometric OW).1 T x
  refine algSpaceModule_eq_of_affine_cover M S hS _ 0 fun T₁ k₁ hk₁ _ => ?_
  obtain ⟨W₁, pt₁, y₁, hy₁⟩ := hloc k₁ hk₁
  rw [map_zero, ← hD_map k₁]
  have hnat : OU.obj.map k₁.op (q'.structureMap.hom.app (op T) x) =
      q'.structureMap.hom.app (op T₁)
        (((Sheaf.ringedInverseImage q'.geometric).obj OW).obj.map k₁.op x) :=
    (NatTrans.naturality_apply q'.structureMap.hom k₁.op x).symm
  rw [hnat, ← hy₁, ← (ringedInverseImage_sections_locally_pulledBack q'.geometric OW).2]
  obtain ⟨R₁, hR₁, hlift⟩ := dmPoint_lift_affine gm hW hU W₁ (⊤ : Sieve W₁)
    (JW.top_mem W₁) T₁ pt₁
  refine algSpaceModule_eq_of_affine_cover M R₁ hR₁ _ 0 fun T₂ k₂ hk₂ _ => ?_
  obtain ⟨W₂, mW, hW₂, -, pt₂, hpt₂⟩ := hlift k₂ hk₂
  rw [map_zero, ← hD_map k₂]
  rw [dmPulledRing_restrict q'.geometric q'.structureMap k₂ pt₁ y₁, ← hpt₂,
    dmPulledRing_map q'.geometric q'.structureMap mW pt₂ y₁]
  let kW : W₂ ⟶ algSpaceEtaleTop W := algSpaceEtale_toTop W W₂
  let kU : T₂ ⟶ algSpaceEtaleTop U := algSpaceEtale_toTop U T₂
  let fW : OW.obj.obj (op W₂) →+* OU.obj.obj (op T₂) :=
    cotangentPulledBackRingSections q'.geometric q'.structureMap pt₂
  let _ : Algebra (OW.obj.obj (op (algSpaceEtaleTop W))) (OW.obj.obj (op W₂)) :=
    (OW.obj.map kW.op).hom.toAlgebra
  have _ : Algebra.FormallyUnramified (OW.obj.obj (op (algSpaceEtaleTop W))) (OW.obj.obj (op W₂)) :=
    RingHom.formallyUnramified_algebraMap.mp
      (EtaleDiffLF.structureSheafCommRing_map_etale (ofAlgSpace W) hW hWtop hW₂ kW).formallyUnramified
  let _ : Module (OW.obj.obj (op W₂)) (M.val.obj (op T₂)) := Module.compHom (M.val.obj (op T₂)) fW
  let _ : Module (OW.obj.obj (op (algSpaceEtaleTop W))) (M.val.obj (op T₂)) :=
    Module.compHom (M.val.obj (op T₂)) (fW.comp (OW.obj.map kW.op).hom)
  have _ : IsScalarTower (OW.obj.obj (op (algSpaceEtaleTop W))) (OW.obj.obj (op W₂))
      (M.val.obj (op T₂)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hvanTop : ∀ r : OW.obj.obj (op (algSpaceEtaleTop W)), D T₂ (fW (OW.obj.map kW.op r)) = 0 := by
    intro r
    change D T₂ (cotangentPulledBackRingSections q'.geometric q'.structureMap pt₂
      (OW.obj.map kW.op r)) = 0
    rw [← dmPulledRing_map q'.geometric q'.structureMap kW pt₂ r]
    have _ := algSpaceEtale_sectionPair_top_subsingleton m T₂
    have hptEq : (q'.geometric.L.map ((presheafToSheaf JW (Type (u + 1))).map
        (yoneda.map kW))).hom.app (op T₂) pt₂ =
        (q'.geometric.L.obj ((presheafToSheaf JW (Type (u + 1))).obj
          (yoneda.obj (algSpaceEtaleTop W)))).obj.map kU.op ptTop :=
      Subsingleton.elim _ _
    rw [hptEq, ← dmPulledRing_restrict q'.geometric q'.structureMap kU ptTop r,
      hD_map kU, hTopZero r, map_zero]
    rfl
  let D_W : Derivation (OW.obj.obj (op (algSpaceEtaleTop W))) (OW.obj.obj (op W₂))
      (M.val.obj (op T₂)) :=
    { toFun := fun y => D T₂ (fW y)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r a => by
        change D T₂ (fW (OW.obj.map kW.op r * a)) = fW (OW.obj.map kW.op r) • D T₂ (fW a)
        rw [map_mul, hD_mul, hvanTop r, smul_zero, add_zero]
      map_one_eq_zero' := by
        have h1 := hvanTop 1
        rwa [map_one] at h1
      leibniz' := fun a b => by
        change D T₂ (fW (a * b)) = fW a • D T₂ (fW b) + fW b • D T₂ (fW a)
        rw [map_mul, hD_mul] }
  have _ : Subsingleton Ω[OW.obj.obj (op W₂) ⁄ OW.obj.obj (op (algSpaceEtaleTop W))] :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have hz : KaehlerDifferential.D (OW.obj.obj (op (algSpaceEtaleTop W))) (OW.obj.obj (op W₂))
      (OW.obj.map mW.op y₁) = 0 := Subsingleton.elim _ _
  have h1 := D_W.liftKaehlerDifferential_comp_D (OW.obj.map mW.op y₁)
  rw [hz, map_zero] at h1
  exact h1.symm

/-- A compatible presheaf derivation `D` into `M = ψ^* Ω_{V/W}` agreeing with `dmPulledDifferential`
at the terminal objects `topV, topU` agrees with `dmPulledDifferential` on every section pair. -/
private theorem affine_derivation_eq_pulledDifferential {U V W : AlgSpace.{u}}
    (hVtop : IsAffineEtaleObject (algSpaceEtaleTop V))
    (ψ : U ⟶ V) (χ : V ⟶ W) :
    let hU := algebraicSpace_isDeligneMumford U
    let hV := algebraicSpace_isDeligneMumford V
    let hW := algebraicSpace_isDeligneMumford W
    let ψm : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace V) := SpaceMap ψ
    let χm : StackInGroupoids.Hom (ofAlgSpace V) (ofAlgSpace W) := SpaceMap χ
    let rψ := inducedEtaleRingedToposMorphism ψm hV hU
    let M := (dmModulePullback ψm hV hU).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism χm hW hV).structureMap).1
    ∀ (D : ∀ T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor,
        (structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor).obj.obj (op T) →+
          M.val.obj (op T)),
      (∀ (T : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor) (a b),
        D T (a * b) = a • D T b + b • D T a) →
      (∀ {T₁ T₂ : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor}
        (f : T₁ ⟶ T₂) (a),
        D T₁ ((structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor).obj.map f.op a) =
          M.val.map f.op (D T₂ a)) →
      ∀ (canonA : (rψ.geometric.L.obj
          ((presheafToSheaf (etaleTopology (ofAlgSpace V).toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj (algSpaceEtaleTop V)))).obj.obj (op (algSpaceEtaleTop U))),
        (∀ b₀ : (structureSheafCommRing (ofAlgSpace V).toSchPseudofunctor).obj.obj
            (op (algSpaceEtaleTop V)),
          D (algSpaceEtaleTop U)
            (cotangentPulledBackRingSections rψ.geometric rψ.structureMap canonA b₀) =
          dmPulledDifferential hW hV hU χm ψm
            (algSpaceEtaleTop V) (algSpaceEtaleTop U) canonA b₀) →
        ∀ (V' : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor)
          (U' : AlgebraicSpaceEtaleObject (ofAlgSpace U).toSchPseudofunctor)
          (a : (rψ.geometric.L.obj
            ((presheafToSheaf (etaleTopology (ofAlgSpace V).toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V'))).obj.obj (op U'))
          (b : (structureSheafCommRing (ofAlgSpace V).toSchPseudofunctor).obj.obj (op V')),
          D U' (cotangentPulledBackRingSections rψ.geometric rψ.structureMap a b) =
          dmPulledDifferential hW hV hU χm ψm V' U' a b := by
  intro hU hV hW ψm χm rψ M D hD_mul hD_map canonA hTopEq V' U' a b
  let OU := structureSheafCommRing (ofAlgSpace U).toSchPseudofunctor
  let OV := structureSheafCommRing (ofAlgSpace V).toSchPseudofunctor
  let JV := etaleTopology (ofAlgSpace V).toSchPseudofunctor
  obtain ⟨R, hR, hlift⟩ := dmPoint_lift_affine ψm hV hU V' (⊤ : Sieve V')
    (JV.top_mem V') U' a
  refine algSpaceModule_eq_of_affine_cover M R hR _ _ fun U'' kU' hkU' _ => ?_
  obtain ⟨V'', mV, hV'', -, a'', ha''⟩ := hlift kU' hkU'
  rw [← hD_map kU']
  rw [dmPulledRing_restrict rψ.geometric rψ.structureMap kU' a b,
    dmPulledDifferential_restrict hW hV hU χm ψm V' kU' a b, ← ha'',
    dmPulledRing_map rψ.geometric rψ.structureMap mV a'' b,
    dmPulledDifferential_map hW hV hU χm ψm mV U'' a'' b]
  let kV : V'' ⟶ algSpaceEtaleTop V := algSpaceEtale_toTop V V''
  let kU : U'' ⟶ algSpaceEtaleTop U := algSpaceEtale_toTop U U''
  let fV : OV.obj.obj (op V'') →+* OU.obj.obj (op U'') :=
    cotangentPulledBackRingSections rψ.geometric rψ.structureMap a''
  let _ : Algebra (OV.obj.obj (op (algSpaceEtaleTop V))) (OV.obj.obj (op V'')) :=
    (OV.obj.map kV.op).hom.toAlgebra
  have _ : Algebra.FormallyEtale (OV.obj.obj (op (algSpaceEtaleTop V))) (OV.obj.obj (op V'')) :=
    RingHom.formallyEtale_algebraMap.mp
      (EtaleDiffLF.structureSheafCommRing_map_etale (ofAlgSpace V) hV hVtop hV'' kV).formallyEtale
  let _ : Module (OV.obj.obj (op V'')) (M.val.obj (op U'')) :=
    Module.compHom (M.val.obj (op U'')) fV
  let _ : Module (OV.obj.obj (op (algSpaceEtaleTop V))) (M.val.obj (op U'')) :=
    Module.compHom (M.val.obj (op U'')) (fV.comp (OV.obj.map kV.op).hom)
  have _ : IsScalarTower (OV.obj.obj (op (algSpaceEtaleTop V))) (OV.obj.obj (op V''))
      (M.val.obj (op U'')) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsScalarTower ℤ (OV.obj.obj (op (algSpaceEtaleTop V))) (OV.obj.obj (op V'')) :=
    IsScalarTower.of_algebraMap_eq fun n => by
      change (n : OV.obj.obj (op V'')) = (OV.obj.map kV.op).hom (n : OV.obj.obj (op (algSpaceEtaleTop V)))
      rw [map_intCast]
  have _ : IsScalarTower ℤ (OV.obj.obj (op V'')) (M.val.obj (op U'')) :=
    IsScalarTower.of_algebraMap_smul fun n m => by
      change fV (n : OV.obj.obj (op V'')) • m = n • m
      rw [map_intCast, Int.cast_smul_eq_zsmul]
  let D₁ : Derivation ℤ (OV.obj.obj (op V'')) (M.val.obj (op U'')) :=
    Derivation.mk'
      (AddMonoidHom.mk' (fun y => D U'' (fV y)) fun x y => by rw [map_add, map_add]).toIntLinearMap
      fun x y => by
        change D U'' (fV (x * y)) = fV x • D U'' (fV y) + fV y • D U'' (fV x)
        rw [map_mul, hD_mul]
  let D₂ : Derivation ℤ (OV.obj.obj (op V'')) (M.val.obj (op U'')) :=
    Derivation.mk'
      (AddMonoidHom.mk'
        (fun y => dmPulledDifferential hW hV hU χm ψm V'' U'' a'' y)
        fun x y => dmPulledDifferential_add hW hV hU χm ψm V'' U'' a'' x y).toIntLinearMap
      fun x y => dmPulledDifferential_mul hW hV hU χm ψm V'' U'' a'' x y
  have hD12 : D₁ = D₂ :=
    EtaleDiffLF.derivation_ext_of_formallyEtale
      (R := ℤ) (A := OV.obj.obj (op (algSpaceEtaleTop V))) (C := OV.obj.obj (op V'')) fun b₀ => by
      change D U'' (cotangentPulledBackRingSections rψ.geometric rψ.structureMap a''
          (OV.obj.map kV.op b₀)) =
        dmPulledDifferential hW hV hU χm ψm V'' U'' a''
          (OV.obj.map kV.op b₀)
      rw [← dmPulledRing_map rψ.geometric rψ.structureMap kV a'' b₀,
        ← dmPulledDifferential_map hW hV hU χm ψm kV U'' a'' b₀]
      have _ := algSpaceEtale_sectionPair_top_subsingleton ψ U''
      have haEq : (rψ.geometric.L.map ((presheafToSheaf JV (Type (u + 1))).map
          (yoneda.map kV))).hom.app (op U'') a'' =
          (rψ.geometric.L.obj ((presheafToSheaf JV (Type (u + 1))).obj
            (yoneda.obj (algSpaceEtaleTop V)))).obj.map kU.op canonA :=
        Subsingleton.elim _ _
      rw [haEq, ← dmPulledRing_restrict rψ.geometric rψ.structureMap kU canonA b₀,
        ← dmPulledDifferential_restrict hW hV hU χm ψm
          (algSpaceEtaleTop V) kU canonA b₀,
        hD_map kU, hTopEq b₀]
  exact congrFun (congrArg DFunLike.coe hD12) (OV.obj.map mV.op b)

/-- For affine schemes `U --ψ--> V --χ--> W` with `ψ` smooth, the canonical transitivity map on
small-étale relative differentials `ψ^* Ω_{V/W} ⟶ Ω_{U/W}` exists, satisfies the section equation,
and is a split monomorphism (hence monic). -/
theorem affineScheme_algSpaceEtaleDifferentials_smoothMono
    {U V W : Scheme.{u}} [IsAffine U] [IsAffine V] [IsAffine W]
    (ψ : U ⟶ V) (χ : V ⟶ W) [Smooth ψ] :
    let Usp := AlgSpace.ofScheme.obj U
    let Vsp := AlgSpace.ofScheme.obj V
    let Wsp := AlgSpace.ofScheme.obj W
    let ψsp := AlgSpace.ofScheme.map ψ
    let χsp := AlgSpace.ofScheme.map χ
    ∃ d, DmRelativeDifferentialOnSections
      (algebraicSpace_isDeligneMumford Wsp)
      (algebraicSpace_isDeligneMumford Vsp)
      (algebraicSpace_isDeligneMumford Wsp)
      (algebraicSpace_isDeligneMumford Usp)
      (SpaceMap χsp) (SpaceMap (ψsp ≫ χsp)) (SpaceMap ψsp) d ∧ Mono d := by
  intro Usp Vsp Wsp ψsp χsp
  have hU := algebraicSpace_isDeligneMumford Usp
  have hV := algebraicSpace_isDeligneMumford Vsp
  have hW := algebraicSpace_isDeligneMumford Wsp
  let ψm : StackInGroupoids.Hom (ofAlgSpace Usp) (ofAlgSpace Vsp) := SpaceMap ψsp
  let χm : StackInGroupoids.Hom (ofAlgSpace Vsp) (ofAlgSpace Wsp) := SpaceMap χsp
  let ψχm : StackInGroupoids.Hom (ofAlgSpace Usp) (ofAlgSpace Wsp) := SpaceMap (ψsp ≫ χsp)
  let rψ := inducedEtaleRingedToposMorphism ψm hV hU
  let q := inducedEtaleRingedToposMorphism χm hW hV
  let q' := inducedEtaleRingedToposMorphism ψχm hW hU
  let Ω := sheafDifferentialPair q.structureMap
  let Ω' := sheafDifferentialPair q'.structureMap
  let M := (dmModulePullback ψm hV hU).obj Ω.1
  let JU := etaleTopology (ofAlgSpace Usp).toSchPseudofunctor
  let JV := etaleTopology (ofAlgSpace Vsp).toSchPseudofunctor
  let OU := structureSheafCommRing (ofAlgSpace Usp).toSchPseudofunctor
  let OV := structureSheafCommRing (ofAlgSpace Vsp).toSchPseudofunctor
  let OW := structureSheafCommRing (ofAlgSpace Wsp).toSchPseudofunctor
  let topU := algSpaceEtaleTop Usp
  let topV := algSpaceEtaleTop Vsp
  let topW := algSpaceEtaleTop Wsp
  -- Step 1: Existence of `d` from `dmRelativeDifferentialOnSquare`.
  have hcell_eq : ψm.vcomp χm = ψχm.vcomp (SpaceMap (𝟙 Wsp)) := by
    have h1 := ofPresheafHom_comp_algSpace (A := Usp) (B := Vsp) (C := Wsp) ψsp.hom χsp.hom
    have h2 := ofPresheafHom_comp_algSpace (A := Usp) (B := Wsp) (C := Wsp)
      (ψsp ≫ χsp).hom (InducedCategory.Hom.hom (𝟙 Wsp))
    change (ofPresheafHom ψsp.hom).vcomp (ofPresheafHom χsp.hom) =
      (ofPresheafHom (ψsp ≫ χsp).hom).vcomp (ofPresheafHom (InducedCategory.Hom.hom (𝟙 Wsp)))
    rw [← h1, ← h2]
    exact congrArg ofPresheafHom (Category.comp_id (ψsp ≫ χsp).hom).symm
  let cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace Usp).toSchPseudofunctor) (G := (ofAlgSpace Wsp).toSchPseudofunctor))
      (ψm.vcomp χm) (ψχm.vcomp (SpaceMap (𝟙 Wsp))) :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace Usp).toSchPseudofunctor) (G := (ofAlgSpace Wsp).toSchPseudofunctor))
      _ _ hcell_eq
  obtain ⟨d, hd, -⟩ := dmRelativeDifferentialOnSquare hW hV hW hU
    χm ψχm ψm (SpaceMap (𝟙 Wsp)) cell
  have hd' := (dmRelativeDifferentialOnSections_iff hW hV hW hU
    χm ψχm ψm d).1 hd
  -- Adjoint evaluation identity.
  have hEvalAdj : ∀ {N : SheafOfModules.{u + 1} (ringCatSheaf OU)} (φ : M ⟶ N)
      (V' : AlgebraicSpaceEtaleObject (ofAlgSpace Vsp).toSchPseudofunctor)
      (U' : AlgebraicSpaceEtaleObject (ofAlgSpace Usp).toSchPseudofunctor)
      (a : (rψ.geometric.L.obj ((presheafToSheaf JV (Type (u + 1))).obj
        (yoneda.obj V'))).obj.obj (op U'))
      (b : OV.obj.obj (op V')),
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose JU (forget AddCommGrpCat.{u + 1})).obj N)
        rψ.geometric a
        (((dmModulePullbackAdj ψm hV hU).homEquiv Ω.1 N φ).val.app (op V') (Ω.2.d b)) =
      φ.val.app (op U') (dmPulledDifferential hW hV hU χm ψm V' U' a b) := by
    intro N φ V' U' a b
    have hψ : (((dmModulePullbackAdj ψm hV hU).homEquiv Ω.1 N φ).val.app (op V')
          (Ω.2.d b)) =
        ((rψ.geometric.R.map ((SheafOfModules.toSheaf _ ⋙
            sheafCompose JU (forget AddCommGrpCat.{u + 1})).map φ)).hom.app (op V')
          (((dmModulePullbackAdj ψm hV hU).unit.app Ω.1).val.app (op V') (Ω.2.d b))) := by
      rw [CategoryTheory.Adjunction.homEquiv_apply]
      rfl
    rw [hψ, dmPulledDifferential_def hW hV hU χm ψm V' U' a b]
    exact evaluateDirectImageSection_map _ _ a _
  -- Step 2: Lift the pulled-back derivation from `Γ(V, ⊤)` to `Γ(U, ⊤)` using formal smoothness.
  obtain ⟨canonA, hcanonA⟩ := exists_schemeTopPoint ψ
  let eU := schemeTopEtaleRingEquiv U
  let eV := schemeTopEtaleRingEquiv V
  let eW := schemeTopEtaleRingEquiv W
  let _ : Module Γ(U, ⊤) (M.val.obj (op topU)) := Module.compHom (M.val.obj (op topU)) eU.toRingHom
  let δV : Γ(V, ⊤) →+ M.val.obj (op topU) :=
    AddMonoidHom.mk'
      (fun b => dmPulledDifferential hW hV hU χm ψm topV topU canonA (eV b))
      fun b₁ b₂ => by
        rw [map_add eV]
        exact dmPulledDifferential_add hW hV hU χm ψm topV topU canonA _ _
  have hδV_mul : ∀ b₁ b₂ : Γ(V, ⊤),
      δV (b₁ * b₂) = ψ.appTop.hom b₁ • δV b₂ + ψ.appTop.hom b₂ • δV b₁ := by
    intro b₁ b₂
    change dmPulledDifferential hW hV hU χm ψm topV topU canonA
      (eV (b₁ * b₂)) = _
    rw [map_mul eV,
      dmPulledDifferential_mul hW hV hU χm ψm topV topU canonA (eV b₁) (eV b₂)]
    have h1 := hcanonA b₁
    have h2 := hcanonA b₂
    change (show (ringCatSheaf OU).obj.obj (op topU) from
        cotangentPulledBackRingSections rψ.geometric rψ.structureMap canonA (eV b₁)) • δV b₂ +
      (show (ringCatSheaf OU).obj.obj (op topU) from
        cotangentPulledBackRingSections rψ.geometric rψ.structureMap canonA (eV b₂)) • δV b₁ = _
    rw [h1, h2]
    rfl
  have hψSmooth : ψ.appTop.hom.FormallySmooth :=
    (HasRingHomProperty.appTop (P := @Smooth) ψ inferInstance).formallySmooth
  obtain ⟨DΓ, hDΓ⟩ := derivation_exists_extension_of_formallySmooth ψ.appTop.hom hψSmooth δV hδV_mul
  let D₀ : Derivation ℤ (OU.obj.obj (op topU)) (M.val.obj (op topU)) :=
    Derivation.mk'
      (DΓ.toLinearMap.toAddMonoidHom.comp eU.symm.toRingHom.toAddMonoidHom).toIntLinearMap
      fun s t => by
        change DΓ (eU.symm (s * t)) = s • DΓ (eU.symm t) + t • DΓ (eU.symm s)
        rw [map_mul eU.symm, DΓ.leibniz]
        change eU (eU.symm s) • DΓ (eU.symm t) + eU (eU.symm t) • DΓ (eU.symm s) = _
        rw [eU.apply_symm_apply, eU.apply_symm_apply]
  have hD₀_pulled : ∀ b : OV.obj.obj (op topV),
      D₀ (cotangentPulledBackRingSections rψ.geometric rψ.structureMap canonA b) =
        dmPulledDifferential hW hV hU χm ψm topV topU canonA b := by
    intro b
    let b₀ := eV.symm b
    have hb : eV b₀ = b := eV.apply_symm_apply b
    rw [← hb, hcanonA b₀]
    change DΓ (eU.symm (eU (ψ.appTop.hom b₀))) = δV b₀
    rw [eU.symm_apply_apply, hDΓ b₀]
  -- Step 3: Extend `D₀` to all étale objects of `U_et`.
  obtain ⟨D, hD_mul, hD_map, hD_top⟩ :=
    algSpaceEtale_derivation_of_affine_top Usp (algSpaceEtaleTop_isAffine U) M D₀
  -- Step 4: Verify `D` vanishes on `q'.structureMap` using `affine_derivation_vanish_base`.
  obtain ⟨ptTop, hptTop⟩ := exists_schemeTopPoint_comp ψ χ
  have hTopZero : ∀ r : OW.obj.obj (op topW),
      D topU (cotangentPulledBackRingSections q'.geometric q'.structureMap ptTop r) = 0 := by
    intro r
    let r₀ := eW.symm r
    have hr : eW r₀ = r := eW.apply_symm_apply r
    rw [← hr, hD_top, hptTop r₀, ← hcanonA (χ.appTop.hom r₀), hD₀_pulled (eV (χ.appTop.hom r₀))]
    exact dmPulledDifferential_vanish_schemeTop ψ χ canonA r₀
  have hD_app : ∀ (T : AlgebraicSpaceEtaleObject (ofAlgSpace Usp).toSchPseudofunctor)
      (x : ((Sheaf.ringedInverseImage q'.geometric).obj OW).obj.obj (op T)),
      D T (q'.structureMap.hom.app (op T) x) = 0 :=
    fun T x => affine_derivation_vanish_base (algSpaceEtaleTop_isAffine W) (ψsp ≫ χsp) M D
      hD_mul hD_map ptTop hTopZero T x
  -- Step 5: Assemble the sheaf derivation and obtain the retraction `ρ : Ω' ⟶ M`.
  let Dder : PresheafOfModulesOfCommRing.Derivation' M.val q'.structureMap.hom :=
    { d := fun {T} => D T.unop
      d_mul := fun {T} s t => hD_mul T.unop s t
      d_map := fun {T₁ T₂} f s => hD_map f.unop s
      d_app := fun {T} x => hD_app T.unop x }
  obtain ⟨ρ, hρ⟩ := (sheafDifferentialPair_universal q'.structureMap M).2 Dder
  have hρ_apply : ∀ (T : AlgebraicSpaceEtaleObject (ofAlgSpace Usp).toSchPseudofunctor)
      (s : OU.obj.obj (op T)), ρ.val.app (op T) (Ω'.2.d s) = D T s := by
    intro T s
    exact congrArg (fun E : PresheafOfModulesOfCommRing.Derivation' M.val q'.structureMap.hom =>
      E.d s) hρ
  -- Step 6: Verify `d ≫ ρ = 𝟙 M`, whence `Mono d`.
  have hretract : d ≫ ρ = 𝟙 M := by
    apply ((dmModulePullbackAdj ψm hV hU).homEquiv Ω.1 M).injective
    have hadj : (dmModulePullbackAdj ψm hV hU).homEquiv Ω.1 M (𝟙 M) =
        (dmModulePullbackAdj ψm hV hU).unit.app Ω.1 := by
      rw [Adjunction.homEquiv_unit]
      apply SheafOfModules.hom_ext
      ext T s
      rfl
    rw [hadj]
    apply (sheafDifferentialPair_universal q.structureMap _).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext V'op
    apply AddMonoidHom.ext
    intro b
    refine evaluateDirectImageSection_ext rψ.geometric
      (F := (SheafOfModules.toSheaf _ ⋙
        sheafCompose JU (forget AddCommGrpCat.{u + 1})).obj M)
      (V := V'op.unop) fun U' a => ?_
    show evaluateDirectImageSection _ a _ = evaluateDirectImageSection _ a _
    simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    rw [hEvalAdj (d ≫ ρ) V'op.unop U' a b, ← dmPulledDifferential_def hW hV hU χm ψm V'op.unop U' a b]
    have hd_eval : d.val.app (op U')
        (dmPulledDifferential hW hV hU χm ψm V'op.unop U' a b) =
        Ω'.2.d (cotangentPulledBackRingSections rψ.geometric rψ.structureMap a b) := by
      rw [← hEvalAdj d V'op.unop U' a b]
      exact hd' V'op.unop U' a b
    change ρ.val.app (op U') (d.val.app (op U') _) =
      dmPulledDifferential hW hV hU χm ψm V'op.unop U' a b
    rw [hd_eval, hρ_apply U']
    exact affine_derivation_eq_pulledDifferential (algSpaceEtaleTop_isAffine V) ψsp χsp D
      hD_mul hD_map canonA (fun b₀ => (hD_top _).trans (hD₀_pulled b₀)) V'op.unop U' a b
  exact ⟨d, hd, mono_of_mono_fac hretract⟩

end HodgeAtoms.Stack
