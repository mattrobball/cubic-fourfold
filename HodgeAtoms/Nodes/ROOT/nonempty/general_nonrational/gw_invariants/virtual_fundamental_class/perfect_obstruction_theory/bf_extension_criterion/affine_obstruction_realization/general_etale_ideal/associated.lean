module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- A quasi-coherent module `G` over the structure sheaf of an affine scheme `U ≅ Spec R`, whose
sections over the identity chart are identified `R`-linearly with `M`, is the étale module
associated to `M`, through any natural identification `θ` of the étale associated module functor
with the associated sheaf; the identification of sections is the unit of the associated sheaf. -/
theorem etaleAssociatedModule_iso_of_terminal_sections
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (G : SheafOfModules.{u + 1} (ringCatSheaf (Struct U))) (hG : G.IsQuasicoherent)
    (M : ModuleCat.{u} R) (z : M ≃+ G.val.obj (op (schemeEtaleObj U (𝟙 U))))
    (hz : ∀ (r : R) (m : M), z (r • m) =
      (show (Struct U).obj.obj (op (schemeEtaleObj U (𝟙 U))) from
        schemeEtaleRingEquiv U (𝟙 U) (((Scheme.ΓSpecIso R).symm ≪≫
          Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv r)) • z m) :
    let φ := ((Scheme.ΓSpecIso R).symm ≪≫
        Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv |>.trans
        (schemeEtaleRingEquiv U (𝟙 U)) |>.trans
        (((sheafToPresheaf _ _).mapIso (structureSheafComparison_gen
          (schemeStack U).toSchPseudofunctor)).app
            (op (schemeEtaleObj U (𝟙 U)))).ringCatIsoToRingEquiv
    ∀ θ : ModuleCat.uliftFunctor.{u + 1, u} R ⋙
          ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom ⋙
          associatedSheafFunctor (structureSheaf (schemeStack U).toSchPseudofunctor)
            (schemeEtaleObjIdentityIsTerminal U) ≅
        etaleAssociatedModuleFunctor.{u, u} R U eU,
      ∃ e : G ≅ (SheafOfModules.restrictScalars
            (structureSheafComparison_gen (schemeStack U).toSchPseudofunctor).hom).obj
              ((etaleAssociatedModuleFunctor R U eU).obj M),
        ∀ k : M, e.hom.val.app (op (schemeEtaleObj U (𝟙 U))) (z k) =
          (θ.hom.app M).val.app (op (schemeEtaleObj U (𝟙 U)))
            ((associatedSheafAdjunction
              (structureSheaf (schemeStack U).toSchPseudofunctor)
              (schemeEtaleObjIdentityIsTerminal U)).unit.app
                ((ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom).obj
                  ((ModuleCat.uliftFunctor.{u + 1, u} R).obj M)) (ULift.up k)) := by
  intro φ θ
  let X := (schemeStack U).toSchPseudofunctor
  let gen := structureSheafComparison_gen X
  let T := schemeEtaleObj U (𝟙 U)
  let hT : IsTerminal T := schemeEtaleObjIdentityIsTerminal U
  let w : R ≃+* Γ(U, ⊤) := ((Scheme.ΓSpecIso R).symm ≪≫
    Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv
  let wT : Γ(U, ⊤) ≃+* (Struct U).obj.obj (op T) := schemeEtaleRingEquiv U (𝟙 U)
  let K := (SheafOfModules.restrictScalars gen.inv).obj G
  have hK : K.IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso gen.symm hG
  let M' := (ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom).obj
    ((ModuleCat.uliftFunctor.{u + 1, u} R).obj M)
  -- scalars on `G(T)` read through the comparison
  have key : ∀ s : (structureSheaf X).obj.obj (op T),
      (gen.inv.hom.app (op T)) s = wT (w (φ.symm s)) := by
    intro s
    have h : (gen.hom.hom.app (op T)) (wT (w (φ.symm s))) = s := φ.apply_symm_apply s
    refine (congrArg (gen.inv.hom.app (op T)) h.symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op T)) gen.hom_inv_id) _
  let za : M' ≃+ G.val.obj (op T) :=
    (show M' ≃+ M from (AddEquiv.ulift : ULift.{u + 1} M ≃+ M)).trans z
  obtain ⟨iz, hiz⟩ : ∃ iz : M' ≅ (SheafOfModules.evaluation (structureSheaf X) (op T)).obj K,
      ∀ k : M, iz.hom (ULift.up k) = z k :=
    ⟨LinearEquiv.toModuleIso
      (show M' ≃ₗ[(structureSheaf X).obj.obj (op T)]
          (SheafOfModules.evaluation (structureSheaf X) (op T)).obj K from
        { toFun := za
          invFun := za.symm
          left_inv := za.symm_apply_apply
          right_inv := za.apply_symm_apply
          map_add' := za.map_add
          map_smul' := fun s n => by
            change z (φ.symm s • (show ULift.{u + 1} M from n).down) =
              ((gen.inv.hom.app (op T)) s) •
                (z (show ULift.{u + 1} M from n).down : G.val.obj (op T))
            rw [hz, key]
            rfl }), fun _ => rfl⟩
  -- the associated sheaf of `M'` is `K`
  let ev := SheafOfModules.evaluation (structureSheaf X) (op T)
  let adj := associatedSheafAdjunction (structureSheaf X) hT
  let As := associatedSheafFunctor (structureSheaf X) hT
  let g : As.obj M' ⟶ K := (adj.homEquiv _ _).symm iz.hom
  have hg : adj.unit.app M' ≫ ev.map g = iz.hom :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  obtain ⟨g', hg'⟩ := (HodgeAtoms.affineEtaleTerminal_evaluation_bijective U ‹_› K (As.obj M')
    hK).2 (iz.inv ≫ adj.unit.app M')
  change ev.map g' = iz.inv ≫ adj.unit.app M' at hg'
  have h1 : g ≫ g' = 𝟙 _ := by
    refine (adj.homEquiv M' (As.obj M')).injective ?_
    have h : adj.unit.app M' ≫ ev.map (g ≫ g') = adj.unit.app M' ≫ ev.map (𝟙 (As.obj M')) := by
      rw [ev.map_comp, ev.map_id, hg', ← Category.assoc, hg, iz.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    exact (adj.homEquiv_unit _ _ _).trans (h.trans (adj.homEquiv_unit _ _ _).symm)
  have h2 : g' ≫ g = 𝟙 K := by
    refine (HodgeAtoms.affineEtaleTerminal_evaluation_bijective U ‹_› K K hK).1 ?_
    change ev.map (g' ≫ g) = ev.map (𝟙 K)
    rw [ev.map_comp, ev.map_id, hg', Category.assoc, hg, Iso.inv_hom_id]
  let gIso : As.obj M' ≅ K := ⟨g, g', h1, h2⟩
  -- `G` is `K` with its scalars restricted back
  have hinv : ∀ (W : (AlgebraicSpaceEtaleObject X)ᵒᵖ)
      (r : (ringCatSheaf (Struct U)).obj.obj W),
      gen.inv.hom.app W (gen.hom.hom.app W r) = r := fun W r =>
    ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app W) gen.hom_inv_id) r
  let ι : G ≅ (SheafOfModules.restrictScalars gen.hom).obj K :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun W => LinearEquiv.toModuleIso
        (show G.val.obj W ≃ₗ[(ringCatSheaf (Struct U)).obj.obj W]
            ((SheafOfModules.restrictScalars gen.hom).obj K).val.obj W from
          { toFun := fun x => x
            invFun := fun x => x
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun r x => by
              change r • x = (gen.inv.hom.app W (gen.hom.hom.app W r)) • (x : G.val.obj W)
              rw [hinv] }))
        (by intros; rfl))
  refine ⟨ι ≪≫ (SheafOfModules.restrictScalars gen.hom).mapIso (gIso.symm ≪≫ θ.app M),
    fun k => ?_⟩
  have h4 : ev.map g' (z k) = adj.unit.app M' (ULift.up k) := by
    rw [hg', ← hiz]
    exact congrArg (adj.unit.app M') (ConcreteCategory.congr_hom iz.hom_inv_id _)
  exact congrArg (fun x => (θ.hom.app M).val.app (op T) x) h4

end HodgeAtoms.Stack
