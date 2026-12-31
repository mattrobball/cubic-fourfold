module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_bundle_vanishing
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_cartesian_lift
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Pretriangulated

namespace HodgeAtoms

universe w

/-- Let `A → F → E` be an exact sequence of sheaves of modules, let `b : L' ⟶ F` and `c : L ⟶ E` form a commutative
square with an epimorphism `k : L' ⟶ L`, and let `A → F` be the composite of `b` with a map `A ⟶ L'` which `k`
kills. A section of `F` and a section of `L` with the same image in `E` come locally from one section of `L'`. -/
theorem sheafModules_square_lift {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A F E L L' : SheafOfModules.{w} R} (i : A ⟶ F) (j : F ⟶ E) (z : i ≫ j = 0)
    (hS : (ShortComplex.mk i j z).Exact) (b : L' ⟶ F) (d : A ⟶ L') (k : L' ⟶ L) (hd : d ≫ b = i) (hk : d ≫ k = 0)
    [Epi k] (c : L ⟶ E) (sq : b ≫ j = k ≫ c) (V : C) (a : F.val.obj (op V)) (l : L.val.obj (op V))
    (h : c.val.app (op V) l = j.val.app (op V) a) :
    ∃ U ∈ J V, ∀ ⦃W : C⦄ (g : W ⟶ V), U g →
      ∃ l' : L'.val.obj (op W), b.val.app (op W) l' = F.val.presheaf.map g.op a ∧
        k.val.app (op W) l' = L.val.presheaf.map g.op l := by
  have hE : (ShortComplex.mk k (0 : L ⟶ L) comp_zero).Exact :=
    (ShortComplex.exact_iff_epi _ rfl).mpr inferInstance
  obtain ⟨U, hU, h₁⟩ := sheafModules_exact_local_lift _ hE V l rfl
  have key : ∀ ⦃W : C⦄ (g : W ⟶ V), U g → ∃ U' ∈ J W, ∀ ⦃W' : C⦄ (g' : W' ⟶ W), U' g' →
      ∃ l' : L'.val.obj (op W'), b.val.app (op W') l' = F.val.presheaf.map (g' ≫ g).op a ∧
        k.val.app (op W') l' = L.val.presheaf.map (g' ≫ g).op l := by
    intro W g hg
    obtain ⟨l₀, hl₀⟩ := h₁ g hg
    let aW : F.val.obj (op W) := F.val.presheaf.map g.op a
    let lW : L.val.obj (op W) := L.val.presheaf.map g.op l
    have hl : k.val.app (op W) l₀ = lW := hl₀
    have ha : j.val.app (op W) aW = E.val.presheaf.map g.op (j.val.app (op V) a) :=
      PresheafOfModules.naturality_apply j.val g.op a
    have hc : c.val.app (op W) lW = E.val.presheaf.map g.op (c.val.app (op V) l) :=
      PresheafOfModules.naturality_apply c.val g.op l
    have hs : j.val.app (op W) (b.val.app (op W) l₀) = c.val.app (op W) (k.val.app (op W) l₀) :=
      congrArg (fun q : L' ⟶ E => q.val.app (op W) l₀) sq
    have h₀ : j.val.app (op W) aW = j.val.app (op W) (b.val.app (op W) l₀) := by
      rw [hs, hl, hc, h, ha]
    obtain ⟨U', hU', h₂⟩ := sheafModules_cartesian_lift i j z hS b d k hd hk W aW l₀ h₀
    refine ⟨U', hU', fun W' g' hg' => ?_⟩
    obtain ⟨l', hb, hk'⟩ := h₂ g' hg'
    refine ⟨l', hb.trans ?_, hk'.trans ?_⟩
    · exact (ConcreteCategory.congr_hom (F.val.presheaf.map_comp g.op g'.op) a).symm
    · have e : k.val.app (op W') (show L'.val.obj (op W') from L'.val.presheaf.map g'.op l₀) =
          L.val.presheaf.map g'.op (k.val.app (op W) l₀) := PresheafOfModules.naturality_apply k.val g'.op l₀
      refine e.trans ?_
      rw [hl]
      exact (ConcreteCategory.congr_hom (L.val.presheaf.map_comp g.op g'.op) l).symm
  choose! U' hU' h₂ using key
  refine ⟨Sieve.bind U.arrows (fun W g _ => U' g), J.bind_covering hU (fun W g hg => hU' g hg), ?_⟩
  rintro W' _ ⟨W, g', g, hg, hg', rfl⟩
  exact h₂ g hg g' hg'

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option backward.isDefEq.respectTransparency false in
/-- Let `A → E → F → A[1]` and `A → L → L' → A[1]` be distinguished triangles such that the dual of `A` has no first cohomology,
and let `α : E ⟶ L` and `β : F ⟶ L'` be compatible with them. In the first cohomology of the duals, a section for `F` and a section
for `L` with the same image for `E` come locally from one section for `L'`. -/
theorem dmStackDual_square_lift
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (T : Triangle (DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))))
    (hT : T ∈ distTriang _)
    (hz : letI := derived_monoidal_structure (FlatRing(site))
      IsZero ((DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1).obj
        ((DmStackDualComplex F hF hStk site hDM v
          (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op T.obj₁))))
    {L L' : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))}
    (α : T.obj₂ ⟶ L) (β : T.obj₃ ⟶ L') (δ : L' ⟶ T.obj₁⟦(1 : ℤ)⟧) (m : L ⟶ L') (hδ : β ≫ δ = T.mor₃)
    (hm : T.mor₂ ≫ β = α ≫ m) (u' : T.obj₁ ⟶ L) (hT' : Triangle.mk u' m δ ∈ distTriang _) :
    letI := derived_monoidal_structure (FlatRing(site))
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let H := DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1
    ∀ (V : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
      (a : (H.obj (dual.obj (op T.obj₃))).val.obj (op V)) (l : (H.obj (dual.obj (op L))).val.obj (op V)),
      (H.map (dual.map α.op)).val.app (op V) l = (H.map (dual.map T.mor₂.op)).val.app (op V) a →
      ∃ U ∈ FlatTopology(F, site) V, ∀ ⦃W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)⦄ (g : W ⟶ V), U g →
        ∃ l' : (H.obj (dual.obj (op L'))).val.obj (op W),
          (H.map (dual.map β.op)).val.app (op W) l' =
            (H.obj (dual.obj (op T.obj₃))).val.presheaf.map g.op a ∧
          (H.map (dual.map m.op)).val.app (op W) l' =
            (H.obj (dual.obj (op L))).val.presheaf.map g.op l := by
  let := derived_monoidal_structure (FlatRing(site))
  intro dual H V a l h
  obtain ⟨w, ex⟩ := dmStackDual_triangle_exact F hF hStk site hDM v T.rotate (rot_of_distTriang T hT) 1
  obtain ⟨w', -⟩ := dmStackDual_triangle_exact F hF hStk site hDM v
    (Triangle.mk u' m δ).rotate (rot_of_distTriang _ hT') 1
  obtain ⟨w₀, ex₀⟩ := dmStackDual_triangle_exact F hF hStk site hDM v (Triangle.mk u' m δ) hT' 1
  have epi : Epi (H.map (dual.map m.op)) := ex₀.epi_f (hz.eq_of_tgt _ _)
  refine sheafModules_square_lift (H.map (dual.map T.mor₃.op)) (H.map (dual.map T.mor₂.op)) w ex
    (H.map (dual.map β.op)) (H.map (dual.map δ.op)) (H.map (dual.map m.op)) ?_ w' (H.map (dual.map α.op)) ?_ V a l h
  · rw [← H.map_comp, ← dual.map_comp, ← hδ, op_comp]
  · rw [← H.map_comp, ← H.map_comp, ← dual.map_comp, ← dual.map_comp, ← op_comp, ← op_comp, hm]

end HodgeAtoms
