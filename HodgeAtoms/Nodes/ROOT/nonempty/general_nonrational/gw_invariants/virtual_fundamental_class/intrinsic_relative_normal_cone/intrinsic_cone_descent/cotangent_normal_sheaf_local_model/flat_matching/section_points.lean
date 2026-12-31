module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (g : GeometricMorphism J K)

/-- A natural identification of direct image sections with evaluation on B
is itself given by evaluation at a universal point. -/
theorem sectionIso_universalPoint (V : C) (B : D)
    (σ : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op V) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op B)) :
    let L := g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
    ∃ p : L.obj.obj (op B), ∀ (F : Sheaf K (Type w)) (s : (g.R.obj F).obj.obj (op V)),
      evaluateDirectImageSection g p s = σ.hom.app F s := by
  intro L
  obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g L V
  let t := e.symm (𝟙 L)
  refine ⟨σ.hom.app L t, ?_⟩
  intro F s
  obtain ⟨a, ha⟩ := evaluateDirectImageSection_equiv g F V
  have ht : (g.R.map (a s)).hom.app (op V) t = s := by
    apply evaluateDirectImageSection_ext g
    intro U p
    rw [evaluateDirectImageSection_map, ← he, ← ha]
    simp [t]
    rfl
  have h := NatTrans.naturality_apply σ.hom (a s) t
  change σ.hom.app F ((g.R.map (a s)).hom.app (op V) t) =
    (a s).hom.app (op B) (σ.hom.app L t) at h
  rw [ht, ha] at h
  exact h.symm

/-- When B represents a sheaf, every generalized point evaluates sections
by restriction along a single arrow to B. -/
theorem evaluateDirectImageSection_of_sectionIso (V : C) (U B : D)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (hB : Presheaf.IsSheaf K (yoneda.obj B))
    (σ : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op V) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op B)) :
    ∃ k : U ⟶ B, ∀ (F : Sheaf K (Type w)) (s : (g.R.obj F).obj.obj (op V)),
      evaluateDirectImageSection g p s = F.obj.map k.op (σ.hom.app F s) := by
  let Y : Sheaf K (Type w) := ⟨yoneda.obj B, hB⟩
  let t := σ.inv.app Y (𝟙 B)
  let k : U ⟶ B := evaluateDirectImageSection (F := Y) g p t
  refine ⟨k, ?_⟩
  intro F s
  let x := σ.hom.app F s
  let f : Y ⟶ F := ⟨yonedaEquiv.symm x⟩
  have h := NatTrans.naturality_apply σ.inv f (𝟙 B)
  change σ.inv.app F (f.hom.app (op B) (𝟙 B)) = (g.R.map f).hom.app (op V) t at h
  have hx : f.hom.app (op B) (𝟙 B) = x := yonedaEquiv.apply_symm_apply x
  rw [hx, show σ.inv.app F x = s from (σ.app F).hom_inv_id_apply s] at h
  exact (congrArg (evaluateDirectImageSection g p) h).trans
    (evaluateDirectImageSection_map g f p t)

end HodgeAtoms.Stack
