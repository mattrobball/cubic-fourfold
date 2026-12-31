module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.module_section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.direct_image_values

/-!
# Sections of the direct image of a module on a family of objects

Let `φ` be a morphism of ringed topoi from the sheaves on a site `D` to the sheaves on a site `C`,
and suppose that on a family of objects `p b` of `C` the direct image of a sheaf of sets has the
sections of that sheaf over objects `q b` of `D`. Then the same holds for sheaves of modules,
compatibly with addition, scalars, restriction and maps of modules.
-/

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w v₁ u₁

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}

/-- Sections of the direct image of a module over the objects `p b` are the sections of the module
over the objects `q b`, compatibly with addition, scalars, restriction and maps of modules. The identification is the given
one of the underlying sheaves of sets. -/
theorem exists_moduleDirectImage_sections_eq (φ : Sheaf.RingedToposMorphism R T)
    {B : Type u₁} [Category.{v₁} B] (p : B ⥤ C) (q : B ⥤ D)
    (d : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op) :
    ∃ e : ∀ (M : SheafOfModules.{w} (ringCatSheaf T)) (b : B),
        ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b)) ≃+ M.val.obj (op (q.obj b)),
      (∀ {M M' : SheafOfModules.{w} (ringCatSheaf T)} (ψ : M ⟶ M') (b : B)
        (x : ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b))),
        e M' b (((Sheaf.moduleDirectImage φ).map ψ).val.app (op (p.obj b)) x) =
          ψ.val.app (op (q.obj b)) (e M b x)) ∧
      (∀ (M : SheafOfModules.{w} (ringCatSheaf T)) {b b' : B} (g : b' ⟶ b)
        (x : ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b))),
        e M b' (((Sheaf.moduleDirectImage φ).obj M).val.map (p.map g).op x) =
          M.val.map (q.map g).op (e M b x)) ∧
      (∀ (M : SheafOfModules.{w} (ringCatSheaf T)) (b : B)
        (r : (ringCatSheaf R).obj.obj (op (p.obj b))) (s : (ringCatSheaf T).obj.obj (op (q.obj b)))
        (_ : (d.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)).app (op b)
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R T
            φ.structureMap).hom.app (op (p.obj b))).hom r) = s)
        (x : ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b))),
        e M b (r • x) = s • e M b x) ∧
      ∀ (M : SheafOfModules.{w} (ringCatSheaf T)) (b : B)
        (x : ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b))),
        e M b x = (d.hom.app ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj M)).app (op b) x := by
  let σ : ∀ b : B, φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op (p.obj b)) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op (q.obj b)) := fun b =>
    Functor.isoWhiskerRight d ((evaluation _ _).obj (op b))
  let g : ∀ (M : SheafOfModules.{w} (ringCatSheaf T)) (b : B),
      ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b)) ≃ M.val.obj (op (q.obj b)) :=
    fun M b => ((σ b).app _).toEquiv
  have hg : ∀ M b x y, g M b (x + y) = g M b x + g M b y := fun M b x y =>
    moduleDirectImage_sectionIso_add φ (σ b) M (g M b) (fun _ => rfl) x y
  refine ⟨fun M b => AddEquiv.mk' (g M b) (hg M b), ?_, ?_, ?_, fun M b x => rfl⟩
  · intro M M' ψ b x
    exact moduleDirectImage_sectionIso_natural φ (σ b) ψ x
  · intro M b b' k x
    exact congrArg (fun t => t x) ((d.hom.app ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M)).naturality k.op)
  · intro M b r s hs x
    exact moduleDirectImage_sectionIso_smul φ (σ b) M r s hs (g M b) (fun _ => rfl) x

/-- Sections of the direct image of a module over the objects `p b` are the sections of the module
over the objects `q b`, compatibly with addition, scalars, restriction and maps of modules. -/
theorem exists_moduleDirectImage_sections (φ : Sheaf.RingedToposMorphism R T)
    {B : Type u₁} [Category.{v₁} B] (p : B ⥤ C) (q : B ⥤ D)
    (d : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op) :
    ∃ e : ∀ (M : SheafOfModules.{w} (ringCatSheaf T)) (b : B),
        ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b)) ≃+ M.val.obj (op (q.obj b)),
      (∀ {M M' : SheafOfModules.{w} (ringCatSheaf T)} (ψ : M ⟶ M') (b : B)
        (x : ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b))),
        e M' b (((Sheaf.moduleDirectImage φ).map ψ).val.app (op (p.obj b)) x) =
          ψ.val.app (op (q.obj b)) (e M b x)) ∧
      (∀ (M : SheafOfModules.{w} (ringCatSheaf T)) {b b' : B} (g : b' ⟶ b)
        (x : ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b))),
        e M b' (((Sheaf.moduleDirectImage φ).obj M).val.map (p.map g).op x) =
          M.val.map (q.map g).op (e M b x)) ∧
      ∀ (M : SheafOfModules.{w} (ringCatSheaf T)) (b : B)
        (r : (ringCatSheaf R).obj.obj (op (p.obj b))) (s : (ringCatSheaf T).obj.obj (op (q.obj b)))
        (_ : (d.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)).app (op b)
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R T
            φ.structureMap).hom.app (op (p.obj b))).hom r) = s)
        (x : ((Sheaf.moduleDirectImage φ).obj M).val.obj (op (p.obj b))),
        e M b (r • x) = s • e M b x := by
  obtain ⟨e, h1, h2, h3, -⟩ := exists_moduleDirectImage_sections_eq φ p q d
  exact ⟨e, h1, h2, h3⟩

end HodgeAtoms.Stack
