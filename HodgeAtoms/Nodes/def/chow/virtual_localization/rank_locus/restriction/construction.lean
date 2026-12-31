module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.general
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.scheme_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_factor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling a map of modules back along a composite of scheme maps is pulling back in two
steps, with the pullback comparison isomorphisms inserted. -/
@[blueprint "rank_locus_restriction_pullback_map_comp"]
theorem schemeModules_pullback_map_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M N : Z.Modules} (φ : M ⟶ N) :
    (Scheme.Modules.pullback (f ≫ g)).map φ =
      (Scheme.Modules.pullbackComp f g).inv.app M ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map φ) ≫
        (Scheme.Modules.pullbackComp f g).hom.app N := by
  have h := (Scheme.Modules.pullbackComp f g).hom.naturality φ
  simp only [Functor.comp_map] at h
  rw [h, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- The inverse of a composite component isomorphism formed from a pullback comparison and
two composable isomorphisms is the composite of the inverses in reverse order. -/
@[blueprint "rank_locus_restriction_pullback_comp_inv_trans"]
theorem schemeModules_pullbackComp_inv_trans {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {M₁ : Z.Modules} {N₁ : Y.Modules} {N₂ : X.Modules}
    (δ₁ : (Scheme.Modules.pullback g).obj M₁ ≅ N₁)
    (δ₂ : (Scheme.Modules.pullback f).obj N₁ ≅ N₂) :
    ((Scheme.Modules.pullbackComp f g).symm.app M₁ ≪≫
        (Scheme.Modules.pullback f).mapIso δ₁ ≪≫ δ₂).inv =
      δ₂.inv ≫ (Scheme.Modules.pullback f).map δ₁.inv ≫
        (Scheme.Modules.pullbackComp f g).hom.app M₁ := by
  have hS : ((Scheme.Modules.pullbackComp f g).symm.app M₁).inv =
      (Scheme.Modules.pullbackComp f g).hom.app M₁ := rfl
  rw [Iso.trans_inv, Iso.trans_inv, Functor.mapIso_inv, Category.assoc, hS]

/-- The restriction formula map: on a chart `A'` of `f'`, the inverse dual pullback
comparison followed by the pullback of `q` from the chosen chart of `f` over the same test
scheme, followed by the conormal square map of the open chart arrow. -/
@[blueprint "rank_locus_restriction_map"]
def conormalRestrictionMap {F' F X : StackInGroupoids.{u}} {j : StackInGroupoids.Hom F' F}
    {f : StackInGroupoids.Hom F X} {f' : StackInGroupoids.Hom F' X}
    {N : StackFiniteLocallyFreeModule F} (q : StackConormalSurjection f N)
    (u : ∀ A' : ClosedBaseChangeChart f', Pseudofunctor.CoGrothendieck F.toSchPseudofunctor)
    (c : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).obj (u A') ⟶ schemePointObject A'.t)
    (hcl : ∀ A' : ClosedBaseChangeChart f', AlgebraicGeometry.IsClosedImmersion
      (show (u A').base ⟶ A'.T from (c A').base))
    (hterm : ∀ A' : ClosedBaseChangeChart f', Nonempty (IsTerminal (CostructuredArrow.mk (c A'))))
    (a0 : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ u A')
    (h0 : ∀ A' : ClosedBaseChangeChart f', A'.immersion ≫ 𝟙 A'.T = (a0 A').base ≫ (c A').base)
    (A' : ClosedBaseChangeChart f')
    (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t) :
    ((stackFiniteLocallyFree_pullback j N).pullback A'.u).dual.obj ⟶
      A'.immersion.conormal.obj :=
  (dualPullbackIsoOfIso (a0 A').base (N.pullback (u A'))
      ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
      (stackFiniteLocallyFree_trans N (a0 A'))).inv ≫
    (Scheme.Modules.pullback (a0 A').base).map
      (q.map ⟨A'.T, A'.t, u A', c A', hcl A', hterm A'⟩ hA') ≫
    @conormalSquareMap _ _ _ _ _ _ _ _
      (ClosedBaseChangeChart.immersion_closed ⟨A'.T, A'.t, u A', c A', hcl A', hterm A'⟩)
      (ClosedBaseChangeChart.immersion_closed A') (h0 A')

/-- Associativity and inverse cancellation for a composite of the form occurring in the
final pasting step of the restriction formula: an isomorphism inverse followed by further
maps, a hom-inverse pair from a pullback comparison, and a dual isomorphism. -/
@[blueprint "rank_locus_restriction_final_algebra"]
theorem restrictionFinalAlgebra {C : Type*} [Category C] {A B D D' E F G : C}
    (δ : A ≅ B) (m₁ : A ⟶ D) (h : D ⟶ D') (i : D' ⟶ D) (hh : h ≫ i = 𝟙 D)
    (m₂ : D ⟶ E) (h' : E ⟶ F) (m₃ : F ⟶ G) :
    m₁ ≫ m₂ ≫ (h' ≫ m₃) =
      δ.hom ≫ ((δ.inv ≫ m₁ ≫ h) ≫ ((i ≫ m₂ ≫ h') ≫ m₃)) := by
  have hh' : ∀ φ : D ⟶ G, h ≫ (i ≫ φ) = φ := fun φ => by
    rw [← Category.assoc, hh, Category.id_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hh']

/-- Final pasting algebra for the restriction formula comparison: the composite of the dual
pullback comparison, the pullback of `q` and the conormal square map is identified with the
dual pullback comparison followed by the restriction formula map, using the pasted square,
the dual transitivity, the pullback expansion and the two formula comparisons. -/
@[blueprint "rank_locus_restriction_final_assembly"]
theorem restrictionFinalAssembly {C : Type*} [Category C]
    {A B D D' E F G J K : C}
    {δ : A ≅ B} {m₁ : A ⟶ D} {h : D ⟶ D'} {i : D' ⟶ D}
    {m₂ : D ⟶ E} {h' : E ⟶ F} {m₃ : F ⟶ G}
    {e₂ : B ⟶ D'} {e₃ : D' ⟶ F} {δ₁ : J ≅ B} {e₁ : J ⟶ K} {s₁ : K ⟶ G}
    {cRM : B ⟶ G}
    (hfin : m₁ ≫ m₂ ≫ (h' ≫ m₃) =
      δ.hom ≫ ((δ.inv ≫ m₁ ≫ h) ≫ ((i ≫ m₂ ≫ h') ≫ m₃)))
    (htransinv : e₂ = δ.inv ≫ m₁ ≫ h)
    (hmapexp : e₃ = i ≫ m₂ ≫ h')
    (hform : e₂ ≫ (e₃ ≫ m₃) = δ₁.inv ≫ e₁ ≫ s₁)
    (hmap : cRM = δ₁.inv ≫ e₁ ≫ s₁) :
    m₁ ≫ m₂ ≫ (h' ≫ m₃) = δ.hom ≫ cRM := by
  rw [hfin, ← htransinv, ← hmapexp, hform, hmap]

/-- The final pasting step for the naturality of the restriction formula map: rewriting
the formula map on `A'₁` by the formula comparison, the dual transitivity and the definition
of the restriction map reduces to the pasted square. -/
@[blueprint "rank_locus_restriction_final_step"]
theorem conormalRestrictionMap_final_step {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X} {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N)
    (u : ∀ A' : ClosedBaseChangeChart f', Pseudofunctor.CoGrothendieck F.toSchPseudofunctor)
    (c : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).obj (u A') ⟶ schemePointObject A'.t)
    (hcl : ∀ A' : ClosedBaseChangeChart f', AlgebraicGeometry.IsClosedImmersion
      (show (u A').base ⟶ A'.T from (c A').base))
    (hterm : ∀ A' : ClosedBaseChangeChart f', Nonempty (IsTerminal (CostructuredArrow.mk (c A'))))
    (a0 : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ u A')
    (h0 : ∀ A' : ClosedBaseChangeChart f', A'.immersion ≫ 𝟙 A'.T = (a0 A').base ≫ (c A').base)
    {cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f'}
    (ha0eq : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).map (a0 A') ≫ c A' =
      conormalCellComponent cell A'.u ≫ A'.arrow)
    (A'₁ A'₂ : ClosedBaseChangeChart f')
    (hA'₁ : IsRepresentableWith (HoldsViaSome @Smooth) A'₁.t)
    (hA'₂ : IsRepresentableWith (HoldsViaSome @Smooth) A'₂.t)
    (a : A'₁.u ⟶ A'₂.u) (b : schemePointObject A'₁.t ⟶ schemePointObject A'₂.t)
    (hcommP' : A'₁.immersion ≫ (𝟙 A'₁.T) ≫ b.base =
      ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base ≫ (c A'₂).base)
    (hform' : (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base
        (N.pullback (u A'₂)) ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂))).inv ≫
      (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base).map
        (q.map ⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩ hA'₂) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed ⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩)
        (ClosedBaseChangeChart.immersion_closed A'₁) hcommP' =
    (dualPullbackIsoOfIso (a0 A'₁).base (N.pullback (u A'₁))
        ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N (a0 A'₁))).inv ≫
      (Scheme.Modules.pullback (a0 A'₁).base).map (q.map ⟨A'₁.T, A'₁.t, u A'₁, c A'₁, hcl A'₁, hterm A'₁⟩ hA'₁) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed ⟨A'₁.T, A'₁.t, u A'₁, c A'₁, hcl A'₁, hterm A'₁⟩)
        (ClosedBaseChangeChart.immersion_closed A'₁) (h0 A'₁))
    (hdualN' : dualPullbackIsoOfIso a.base
        ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
        ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback j N) a) =
      dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a).base
        (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₂.u))
        (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₁.u))
        (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a)))
    (htransinv : (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base
        (N.pullback (u A'₂)) (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₁.u))
        (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂))).inv =
      (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a).base
          (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₂.u))
          (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₁.u))
          (stackFiniteLocallyFree_trans N
            ((Pseudofunctor.CoGrothendieck.map j).map a))).inv ≫
        (Scheme.Modules.pullback a.base).map
          (dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
              (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₂.u))
              (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
        (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app
          (N.pullback (u A'₂)).dual.obj)
    (hmapexp : (Scheme.Modules.pullback
          ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base).map
        (q.map ⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩ hA'₂) =
        (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).inv.app
            (N.pullback (u A'₂)).dual.obj ≫
          (Scheme.Modules.pullback a.base).map
            ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map ⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩ hA'₂)) ≫
          (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app
            (⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩ : ClosedBaseChangeChart f).immersion.conormal.obj) :
    (Scheme.Modules.pullback a.base).map
        (dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
          ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
          (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
      (Scheme.Modules.pullback a.base).map
        ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map ⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩ hA'₂)) ≫
      ((Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app
          (⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩ : ClosedBaseChangeChart f).immersion.conormal.obj ≫
        @conormalSquareMap _ _ _ _ _ _ _ _
          (ClosedBaseChangeChart.immersion_closed ⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩)
          (ClosedBaseChangeChart.immersion_closed A'₁) hcommP') =
    (dualPullbackIsoOfIso a.base
        ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
        ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback j N) a)).hom ≫
      conormalRestrictionMap q u c hcl hterm a0 h0 A'₁ hA'₁ := by
  let A0 : ∀ A' : ClosedBaseChangeChart f', ClosedBaseChangeChart f := fun A' =>
    ⟨A'.T, A'.t, u A', c A', hcl A', hterm A'⟩
  have h0A0 : ∀ A' : ClosedBaseChangeChart f',
      A'.immersion ≫ (𝟙 A'.T) = (a0 A').base ≫ (A0 A').immersion := by
    intro A'
    have h1 : (a0 A').base ≫ (c A').base = A'.immersion := by
      have h := congrArg (fun φ => φ.base) (ha0eq A')
      change (a0 A').base ≫ (c A').base =
        (conormalCellComponent cell A'.u).base ≫ A'.arrow.base at h
      rw [conormalCellComponent_base] at h
      exact h.trans (Category.id_comp _)
    exact (Category.comp_id _).trans h1.symm
  have hmap₁ : conormalRestrictionMap q u c hcl hterm a0 h0 A'₁ hA'₁ =
      (dualPullbackIsoOfIso (a0 A'₁).base (N.pullback (u A'₁))
          ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
          (stackFiniteLocallyFree_trans N (a0 A'₁))).inv ≫
        (Scheme.Modules.pullback (a0 A'₁).base).map (q.map (A0 A'₁) hA'₁) ≫
        @conormalSquareMap _ _ _ _ _ _ _ _
          (ClosedBaseChangeChart.immersion_closed (A0 A'₁))
          (ClosedBaseChangeChart.immersion_closed A'₁) (h0A0 A'₁) := rfl
  have hform'A0 : (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base
        (N.pullback (u A'₂)) ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂))).inv ≫
      (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base).map
        (q.map (A0 A'₂) hA'₂) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
        (ClosedBaseChangeChart.immersion_closed A'₁) hcommP' =
    (dualPullbackIsoOfIso (a0 A'₁).base (N.pullback (u A'₁))
        ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N (a0 A'₁))).inv ≫
      (Scheme.Modules.pullback (a0 A'₁).base).map (q.map (A0 A'₁) hA'₁) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'₁))
        (ClosedBaseChangeChart.immersion_closed A'₁) (h0A0 A'₁) := hform'
  have hmapexpA0 : (Scheme.Modules.pullback
          ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base).map
        (q.map (A0 A'₂) hA'₂) =
        (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).inv.app
            (N.pullback (u A'₂)).dual.obj ≫
          (Scheme.Modules.pullback a.base).map
            ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂)) ≫
          (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app
            (A0 A'₂).immersion.conormal.obj := hmapexp
  have htransinvA0 : (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base
        (N.pullback (u A'₂)) ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂))).inv =
      (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a).base (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₂.u)) (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₁.u)) (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a))).inv ≫
        (Scheme.Modules.pullback a.base).map (dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂)) (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₂.u)) (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
        (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app (N.pullback (u A'₂)).dual.obj := htransinv
  have hfin := restrictionFinalAlgebra
    (δ := dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a).base
      (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₂.u))
      (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₁.u))
      (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a)))
    (m₁ := (Scheme.Modules.pullback a.base).map
      (dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
        (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₂.u))
        (stackFiniteLocallyFree_trans N (a0 A'₂))).inv)
    (h := (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app
      (N.pullback (u A'₂)).dual.obj)
    (i := (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).inv.app
      (N.pullback (u A'₂)).dual.obj)
    (hh := (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom_inv_id_app
      (N.pullback (u A'₂)).dual.obj)
    (m₂ := (Scheme.Modules.pullback a.base).map
      ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂)))
    (h' := (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app
      (A0 A'₂).immersion.conormal.obj)
    (m₃ := @conormalSquareMap _ _ _ _ _ _ _ _
      (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
      (ClosedBaseChangeChart.immersion_closed A'₁) hcommP')
  rw [hdualN']
  exact restrictionFinalAssembly (htransinv := htransinvA0) (hmapexp := hmapexpA0)
    (hform := hform'A0) (hmap := hmap₁) (hfin := hfin)


/-- The formula for the restriction map on the first chart, written with the chart arrow
that first restricts along `j` and then compares with the chosen chart: this composite equals
the one through the induced arrow between the chosen charts, by uniqueness of arrows into the
terminal base change. -/
@[blueprint "rank_locus_restriction_formula_transport"]
theorem conormalRestrictionMap_formula_transport {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X} {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N)
    (u : ∀ A' : ClosedBaseChangeChart f', Pseudofunctor.CoGrothendieck F.toSchPseudofunctor)
    (c : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).obj (u A') ⟶ schemePointObject A'.t)
    (hcl : ∀ A' : ClosedBaseChangeChart f', AlgebraicGeometry.IsClosedImmersion
      (show (u A').base ⟶ A'.T from (c A').base))
    (hterm : ∀ A' : ClosedBaseChangeChart f', Nonempty (IsTerminal (CostructuredArrow.mk (c A'))))
    (a0 : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ u A')
    (h0 : ∀ A' : ClosedBaseChangeChart f', A'.immersion ≫ 𝟙 A'.T = (a0 A').base ≫ (c A').base)
    {cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f'}
    (ha0eq : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).map (a0 A') ≫ c A' =
      conormalCellComponent cell A'.u ≫ A'.arrow)
    (A'₁ A'₂ : ClosedBaseChangeChart f')
    (hA'₁ : IsRepresentableWith (HoldsViaSome @Smooth) A'₁.t)
    (hA'₂ : IsRepresentableWith (HoldsViaSome @Smooth) A'₂.t)
    (a : A'₁.u ⟶ A'₂.u) (b : schemePointObject A'₁.t ⟶ schemePointObject A'₂.t)
    (hcomm : (Pseudofunctor.CoGrothendieck.map f').map a ≫ A'₂.arrow = A'₁.arrow ≫ b)
    (sq : IsPullback A'₁.immersion a.base b.base A'₂.immersion) :
    ∃ hcommP' : A'₁.immersion ≫ (𝟙 A'₁.T) ≫ b.base =
      ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base ≫ (c A'₂).base,
    (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base
        (N.pullback (u A'₂)) ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂))).inv ≫
      (Scheme.Modules.pullback ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base).map
        (q.map ⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩ hA'₂) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed ⟨A'₂.T, A'₂.t, u A'₂, c A'₂, hcl A'₂, hterm A'₂⟩)
        (ClosedBaseChangeChart.immersion_closed A'₁) hcommP' =
    (dualPullbackIsoOfIso (a0 A'₁).base (N.pullback (u A'₁))
        ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N (a0 A'₁))).inv ≫
      (Scheme.Modules.pullback (a0 A'₁).base).map (q.map ⟨A'₁.T, A'₁.t, u A'₁, c A'₁, hcl A'₁, hterm A'₁⟩ hA'₁) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed ⟨A'₁.T, A'₁.t, u A'₁, c A'₁, hcl A'₁, hterm A'₁⟩)
        (ClosedBaseChangeChart.immersion_closed A'₁) (h0 A'₁) := by
  let A0 : ∀ A' : ClosedBaseChangeChart f', ClosedBaseChangeChart f := fun A' =>
    ⟨A'.T, A'.t, u A', c A', hcl A', hterm A'⟩
  have h0 : ∀ A' : ClosedBaseChangeChart f',
      A'.immersion ≫ (𝟙 A'.T) = (a0 A').base ≫ (A0 A').immersion := by
    intro A'
    have h1 : (a0 A').base ≫ (c A').base = A'.immersion := by
      have h := congrArg (fun φ => φ.base) (ha0eq A')
      change (a0 A').base ≫ (c A').base =
        (conormalCellComponent cell A'.u).base ≫ A'.arrow.base at h
      rw [conormalCellComponent_base] at h
      exact h.trans (Category.id_comp _)
    exact (Category.comp_id _).trans h1.symm
  have : AlgebraicGeometry.IsClosedImmersion A'₁.immersion :=
    ClosedBaseChangeChart.immersion_closed A'₁
  have : AlgebraicGeometry.IsClosedImmersion A'₂.immersion :=
    ClosedBaseChangeChart.immersion_closed A'₂
  have : AlgebraicGeometry.IsClosedImmersion (A0 A'₁).immersion :=
    ClosedBaseChangeChart.immersion_closed (A0 A'₁)
  have : AlgebraicGeometry.IsClosedImmersion (A0 A'₂).immersion :=
    ClosedBaseChangeChart.immersion_closed (A0 A'₂)
  obtain ⟨c₂, hc₂eq, hc₂uniq⟩ := (terminal_arrow_iff (c A'₂)).1 (hterm A'₂) (u A'₁)
    (c A'₁ ≫ b)
  have sqc : IsPullback (A0 A'₁).immersion c₂.base b.base (A0 A'₂).immersion :=
    (isPullback_of_terminal_arrows (c A'₂) (hterm A'₂) (c A'₁) (hterm A'₁) b c₂
      hc₂eq.symm).flip
  have ha0c : a0 A'₁ ≫ c₂ =
      (Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂ := by
    obtain ⟨κ, hκ, hκu⟩ := (terminal_arrow_iff (c A'₂)).1 (hterm A'₂)
      ((Pseudofunctor.CoGrothendieck.map j).obj A'₁.u)
      ((Pseudofunctor.CoGrothendieck.map f).map (a0 A'₁) ≫ c A'₁ ≫ b)
    have hκ1 : κ = a0 A'₁ ≫ c₂ := by
      refine (hκu _ ?_).symm
      calc (Pseudofunctor.CoGrothendieck.map f).map (a0 A'₁ ≫ c₂) ≫ c A'₂
        = (Pseudofunctor.CoGrothendieck.map f).map (a0 A'₁) ≫
              ((Pseudofunctor.CoGrothendieck.map f).map c₂ ≫ c A'₂) :=
            (congrArg (· ≫ c A'₂) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)
        _ = (Pseudofunctor.CoGrothendieck.map f).map (a0 A'₁) ≫ c A'₁ ≫ b :=
            congrArg _ hc₂eq
    have hκ2 : κ = (Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂ := by
      refine (hκu _ ?_).symm
      calc (Pseudofunctor.CoGrothendieck.map f).map
            ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂) ≫ c A'₂
        = (Pseudofunctor.CoGrothendieck.map f).map
              ((Pseudofunctor.CoGrothendieck.map j).map a) ≫
              ((Pseudofunctor.CoGrothendieck.map f).map (a0 A'₂) ≫ c A'₂) :=
            (congrArg (· ≫ c A'₂) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)
        _ = (Pseudofunctor.CoGrothendieck.map f).map
              ((Pseudofunctor.CoGrothendieck.map j).map a) ≫
              (conormalCellComponent cell A'₂.u ≫ A'₂.arrow) :=
            congrArg _ (ha0eq A'₂)
        _ = ((Pseudofunctor.CoGrothendieck.map f).map
              ((Pseudofunctor.CoGrothendieck.map j).map a) ≫
              conormalCellComponent cell A'₂.u) ≫ A'₂.arrow :=
            (Category.assoc _ _ _).symm
        _ = (conormalCellComponent cell A'₁.u ≫
              (Pseudofunctor.CoGrothendieck.map f').map a) ≫ A'₂.arrow :=
            congrArg (· ≫ A'₂.arrow) (conormalCellComponent_naturality cell a)
        _ = conormalCellComponent cell A'₁.u ≫
              ((Pseudofunctor.CoGrothendieck.map f').map a ≫ A'₂.arrow) :=
            Category.assoc _ _ _
        _ = conormalCellComponent cell A'₁.u ≫ (A'₁.arrow ≫ b) :=
            congrArg _ hcomm
        _ = ((Pseudofunctor.CoGrothendieck.map f).map (a0 A'₁) ≫ c A'₁) ≫ b :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) (ha0eq A'₁).symm)
        _ = (Pseudofunctor.CoGrothendieck.map f).map (a0 A'₁) ≫ c A'₁ ≫ b :=
            Category.assoc _ _ _
    exact hκ1.symm.trans hκ2
  have hcommP : A'₁.immersion ≫ (b.base ≫ 𝟙 A'₂.T) =
      (a.base ≫ (a0 A'₂).base) ≫ (A0 A'₂).immersion :=
    (congrArg (A'₁.immersion ≫ ·) (Category.comp_id _)).trans
      (sq.w.trans
        ((congrArg (a.base ≫ ·) ((Category.comp_id _).symm.trans (h0 A'₂))).trans
          (Category.assoc _ _ _).symm))
  have hcommc : A'₁.immersion ≫ ((𝟙 A'₁.T) ≫ b.base) =
      ((a0 A'₁).base ≫ c₂.base) ≫ (A0 A'₂).immersion :=
    (congrArg (A'₁.immersion ≫ ·) (Category.id_comp _)).trans
      ((congrArg (A'₁.immersion ≫ ·) (Category.comp_id _).symm).trans
        (hcommP.trans
          (congrArg (· ≫ (A0 A'₂).immersion) (congrArg (fun φ => φ.base) ha0c.symm))))
  have hform := conormalSurjection_formula_comp q A'₁ (A0 A'₁) (A0 A'₂) hA'₁ hA'₂
    (a0 A'₁) (𝟙 _) (h0 A'₁) c₂ b hc₂eq sqc hcommc
  have hexist : ∃ h : A'₁.immersion ≫ ((𝟙 A'₁.T) ≫ b.base) =
        ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base ≫
          (A0 A'₂).immersion,
      (dualPullbackIsoOfIso
          ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base
          (N.pullback (u A'₂))
          ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
          (stackFiniteLocallyFree_trans N
            ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂))).inv ≫
      (Scheme.Modules.pullback
          ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base).map
        (q.map (A0 A'₂) hA'₂) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
        (ClosedBaseChangeChart.immersion_closed A'₁) h =
      (dualPullbackIsoOfIso (a0 A'₁).base (N.pullback (u A'₁))
        ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N (a0 A'₁))).inv ≫
      (Scheme.Modules.pullback (a0 A'₁).base).map (q.map (A0 A'₁) hA'₁) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'₁))
        (ClosedBaseChangeChart.immersion_closed A'₁) (h0 A'₁) := by
    have h := ha0c ▸ (show ∃ h : A'₁.immersion ≫
          ((𝟙 A'₁.T) ≫ b.base) =
        (a0 A'₁ ≫ c₂).base ≫ (A0 A'₂).immersion,
      (dualPullbackIsoOfIso (a0 A'₁ ≫ c₂).base
          (N.pullback (u A'₂))
          ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
          (stackFiniteLocallyFree_trans N (a0 A'₁ ≫ c₂))).inv ≫
      (Scheme.Modules.pullback (a0 A'₁ ≫ c₂).base).map (q.map (A0 A'₂) hA'₂) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
        (ClosedBaseChangeChart.immersion_closed A'₁) h =
      (dualPullbackIsoOfIso (a0 A'₁).base (N.pullback (u A'₁))
        ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans N (a0 A'₁))).inv ≫
      (Scheme.Modules.pullback (a0 A'₁).base).map (q.map (A0 A'₁) hA'₁) ≫
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'₁))
        (ClosedBaseChangeChart.immersion_closed A'₁) (h0 A'₁) from
      ⟨hcommc, hform⟩)
    exact h
  exact hexist

/-- The inverse of the dual pullback comparison along a restricted arrow followed by the
comparison with a chosen object is the composite of the two inverses and the comparison of
pullbacks. -/
@[blueprint "rank_locus_restriction_dual_inv_comp"]
theorem dualPullbackIsoOfIso_restriction_inv {F' F : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom F' F) (N : StackFiniteLocallyFreeModule F)
    {x y : Pseudofunctor.CoGrothendieck F'.toSchPseudofunctor} (a : x ⟶ y)
    {z : Pseudofunctor.CoGrothendieck F.toSchPseudofunctor}
    (k : (Pseudofunctor.CoGrothendieck.map j).obj y ⟶ z) :
    (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a ≫ k).base
        (N.pullback z) (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj x))
        (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map j).map a ≫ k))).inv =
      (dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a).base
          (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj y))
          (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj x))
          (stackFiniteLocallyFree_trans N
            ((Pseudofunctor.CoGrothendieck.map j).map a))).inv ≫
        (Scheme.Modules.pullback a.base).map
          (dualPullbackIsoOfIso k.base (N.pullback z)
              (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj y))
              (stackFiniteLocallyFree_trans N k)).inv ≫
        (Scheme.Modules.pullbackComp a.base k.base).hom.app
          (N.pullback z).dual.obj := by
  have hiso : dualPullbackIsoOfIso
        ((Pseudofunctor.CoGrothendieck.map j).map a ≫ k).base
        (N.pullback z)
        (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj x))
        (stackFiniteLocallyFree_trans N
          ((Pseudofunctor.CoGrothendieck.map j).map a ≫ k)) =
      (Scheme.Modules.pullbackComp a.base k.base).symm.app _ ≪≫
        (Scheme.Modules.pullback a.base).mapIso
          (dualPullbackIsoOfIso k.base (N.pullback z)
            (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj y))
            (stackFiniteLocallyFree_trans N k)) ≪≫
        dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a).base
          (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj y))
          (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj x))
          (stackFiniteLocallyFree_trans N
            ((Pseudofunctor.CoGrothendieck.map j).map a)) := by
    apply Iso.ext
    simp only [Iso.trans_hom]
    exact dualPullbackIsoOfIso_trans_comp N
      ((Pseudofunctor.CoGrothendieck.map j).map a) k
  rw [hiso]
  exact schemeModules_pullbackComp_inv_trans a.base k.base _ _

/-- Naturality of the restriction formula map `conormalRestrictionMap`: for charts
`A'₁ A'₂` of `f'` and a commuting square over the cell, the pullback of the formula map along
the chart arrow followed by the conormal cartesian map equals the dual pullback comparison
followed by the formula map on `A'₁`. -/
@[blueprint "rank_locus_restriction_naturality"]
theorem conormalRestrictionMap_naturality {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X} {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N)
    {cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f'}
    (u : ∀ A' : ClosedBaseChangeChart f', Pseudofunctor.CoGrothendieck F.toSchPseudofunctor)
    (c : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).obj (u A') ⟶ schemePointObject A'.t)
    (hcl : ∀ A' : ClosedBaseChangeChart f', AlgebraicGeometry.IsClosedImmersion
      (show (u A').base ⟶ A'.T from (c A').base))
    (hterm : ∀ A' : ClosedBaseChangeChart f', Nonempty (IsTerminal (CostructuredArrow.mk (c A'))))
    (a0 : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ u A')
    (h0 : ∀ A' : ClosedBaseChangeChart f', A'.immersion ≫ 𝟙 A'.T = (a0 A').base ≫ (c A').base)
    (ha0eq : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).map (a0 A') ≫ c A' =
      conormalCellComponent cell A'.u ≫ A'.arrow) :
    ∀ (A'₁ A'₂ : ClosedBaseChangeChart f')
      (hA'₁ : IsRepresentableWith (HoldsViaSome @Smooth) A'₁.t)
      (hA'₂ : IsRepresentableWith (HoldsViaSome @Smooth) A'₂.t)
      (a : A'₁.u ⟶ A'₂.u) (b : schemePointObject A'₁.t ⟶ schemePointObject A'₂.t)
      (hcomm : (Pseudofunctor.CoGrothendieck.map f').map a ≫ A'₂.arrow =
        A'₁.arrow ≫ b)
      (sq : IsPullback A'₁.immersion a.base b.base A'₂.immersion),
      (Scheme.Modules.pullback a.base).map
          (conormalRestrictionMap q u c hcl hterm a0 h0 A'₂ hA'₂) ≫
          @conormalCartesianMap _ _ _ _ _ _ _ _
            (ClosedBaseChangeChart.immersion_closed A'₂)
            (ClosedBaseChangeChart.immersion_closed A'₁) sq =
        (dualPullbackIsoOfIso a.base
          ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback j N) a)).hom ≫
          conormalRestrictionMap q u c hcl hterm a0 h0 A'₁ hA'₁ := by
  intro A'₁ A'₂ hA'₁ hA'₂ a b hcomm sq
  let A0 : ∀ A' : ClosedBaseChangeChart f', ClosedBaseChangeChart f := fun A' =>
    ⟨A'.T, A'.t, u A', c A', hcl A', hterm A'⟩
  have h0 : ∀ A' : ClosedBaseChangeChart f',
      A'.immersion ≫ (𝟙 A'.T) = (a0 A').base ≫ (A0 A').immersion := by
    intro A'
    have h1 : (a0 A').base ≫ (c A').base = A'.immersion := by
      have h := congrArg (fun φ => φ.base) (ha0eq A')
      change (a0 A').base ≫ (c A').base =
        (conormalCellComponent cell A'.u).base ≫ A'.arrow.base at h
      rw [conormalCellComponent_base] at h
      exact h.trans (Category.id_comp _)
    exact (Category.comp_id _).trans h1.symm
  have : AlgebraicGeometry.IsClosedImmersion A'₁.immersion :=
    ClosedBaseChangeChart.immersion_closed A'₁
  have : AlgebraicGeometry.IsClosedImmersion A'₂.immersion :=
    ClosedBaseChangeChart.immersion_closed A'₂
  have : AlgebraicGeometry.IsClosedImmersion (A0 A'₁).immersion :=
    ClosedBaseChangeChart.immersion_closed (A0 A'₁)
  have : AlgebraicGeometry.IsClosedImmersion (A0 A'₂).immersion :=
    ClosedBaseChangeChart.immersion_closed (A0 A'₂)
  have hcommP : A'₁.immersion ≫ (b.base ≫ 𝟙 A'₂.T) =
      (a.base ≫ (a0 A'₂).base) ≫ (A0 A'₂).immersion :=
    (congrArg (A'₁.immersion ≫ ·) (Category.comp_id _)).trans
      (sq.w.trans
        ((congrArg (a.base ≫ ·) ((Category.comp_id _).symm.trans (h0 A'₂))).trans
          (Category.assoc _ _ _).symm))
  have hdualN' : dualPullbackIsoOfIso a.base
        ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
        ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback j N) a) =
      dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map j).map a).base
        (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₂.u))
        (N.pullback ((Pseudofunctor.CoGrothendieck.map j).obj A'₁.u))
        (stackFiniteLocallyFree_trans N
          ((Pseudofunctor.CoGrothendieck.map j).map a)) :=
    congrArg (dualPullbackIsoOfIso a.base _ _)
      (stackFiniteLocallyFree_trans_pullback j N a)
  have htransinv := dualPullbackIsoOfIso_restriction_inv j N a (a0 A'₂)
  have hpaste := @HodgeAtoms.conormalSquareMap_pasting _ _ _ _ _ _ _ _ _ _ _ _ _
    (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
    (ClosedBaseChangeChart.immersion_closed A'₂)
    (ClosedBaseChangeChart.immersion_closed A'₁) (h0 A'₂) sq.w hcommP
  have hccmeq : @conormalCartesianMap _ _ _ _ _ _ _ _
      (ClosedBaseChangeChart.immersion_closed A'₂)
      (ClosedBaseChangeChart.immersion_closed A'₁) sq =
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed A'₂)
        (ClosedBaseChangeChart.immersion_closed A'₁) sq.w :=
    @conormalCartesianMap_eq_conormalSquareMap _ _ _ _ _ _ _ _
      (ClosedBaseChangeChart.immersion_closed A'₂)
      (ClosedBaseChangeChart.immersion_closed A'₁) sq
  obtain ⟨hcommP', hform'⟩ := conormalRestrictionMap_formula_transport q u c hcl hterm a0 h0
    ha0eq A'₁ A'₂ hA'₁ hA'₂ a b hcomm sq
  have hcsm : @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
        (ClosedBaseChangeChart.immersion_closed A'₁) hcommP' =
      @conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
        (ClosedBaseChangeChart.immersion_closed A'₁) hcommP := by
    have hcong := @HodgeAtoms.conormalSquareMap_congr _ _ _ _ _ _ _ _ _ _
      (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
      (ClosedBaseChangeChart.immersion_closed A'₁) hcommP' hcommP
      ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
    rw [hcong]
    exact Category.id_comp _
  have hmapexp : (Scheme.Modules.pullback
        ((Pseudofunctor.CoGrothendieck.map j).map a ≫ a0 A'₂).base).map
      (q.map (A0 A'₂) hA'₂) =
      (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).inv.app
          (N.pullback (u A'₂)).dual.obj ≫
        (Scheme.Modules.pullback a.base).map
          ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂)) ≫
        (Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app
          (A0 A'₂).immersion.conormal.obj :=
    schemeModules_pullback_map_comp a.base (a0 A'₂).base (q.map (A0 A'₂) hA'₂)
  show (Scheme.Modules.pullback a.base).map (conormalRestrictionMap q u c hcl hterm a0 h0 A'₂ hA'₂) ≫
      @conormalCartesianMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed A'₂)
        (ClosedBaseChangeChart.immersion_closed A'₁) sq =
    (dualPullbackIsoOfIso a.base
      ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
      ((stackFiniteLocallyFree_pullback j N).pullback A'₁.u)
      (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback j N) a)).hom ≫
      conormalRestrictionMap q u c hcl hterm a0 h0 A'₁ hA'₁
  refine Eq.trans (b := (Scheme.Modules.pullback a.base).map
          (dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
            ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
            (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
        (Scheme.Modules.pullback a.base).map
          ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂)) ≫
        ((Scheme.Modules.pullback a.base).map
          (@conormalSquareMap _ _ _ _ _ _ _ _
            (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
            (ClosedBaseChangeChart.immersion_closed A'₂) (h0 A'₂)) ≫
          @conormalSquareMap _ _ _ _ _ _ _ _
            (ClosedBaseChangeChart.immersion_closed A'₂)
            (ClosedBaseChangeChart.immersion_closed A'₁) sq.w)) (by
        have hmap : (Scheme.Modules.pullback a.base).map (conormalRestrictionMap q u c hcl hterm a0 h0 A'₂ hA'₂) =
            (Scheme.Modules.pullback a.base).map
              ((dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
                  ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
                  (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
                (Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂) ≫
                @conormalSquareMap _ _ _ _ _ _ _ _
                  (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
                  (ClosedBaseChangeChart.immersion_closed A'₂) (h0 A'₂)) := rfl
        have hdist : (Scheme.Modules.pullback a.base).map
              ((dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
                  ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
                  (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
                (Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂) ≫
                @conormalSquareMap _ _ _ _ _ _ _ _
                  (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
                  (ClosedBaseChangeChart.immersion_closed A'₂) (h0 A'₂)) =
            (Scheme.Modules.pullback a.base).map
                (dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
                  ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
                  (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
              (Scheme.Modules.pullback a.base).map
                ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂)) ≫
              (Scheme.Modules.pullback a.base).map
                (@conormalSquareMap _ _ _ _ _ _ _ _
                  (ClosedBaseChangeChart.immersion_closed (A0 A'₂))
                  (ClosedBaseChangeChart.immersion_closed A'₂) (h0 A'₂)) :=
          (Functor.map_comp _ _ _).trans (congrArg _ (Functor.map_comp _ _ _))
        exact (congrArg₂ (· ≫ ·) hmap hccmeq).trans
          ((congrArg (· ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed A'₂) (ClosedBaseChangeChart.immersion_closed A'₁) sq.w) hdist).trans
            ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))))
    (Eq.trans (congrArg (fun φ => (Scheme.Modules.pullback a.base).map
            (dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
              ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
              (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
          (Scheme.Modules.pullback a.base).map
            ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂)) ≫ φ)
          hpaste)
      (Eq.trans (congrArg (fun φ => (Scheme.Modules.pullback a.base).map
            (dualPullbackIsoOfIso (a0 A'₂).base (N.pullback (u A'₂))
              ((stackFiniteLocallyFree_pullback j N).pullback A'₂.u)
              (stackFiniteLocallyFree_trans N (a0 A'₂))).inv ≫
          (Scheme.Modules.pullback a.base).map
            ((Scheme.Modules.pullback (a0 A'₂).base).map (q.map (A0 A'₂) hA'₂)) ≫
          ((Scheme.Modules.pullbackComp a.base (a0 A'₂).base).hom.app
            (A0 A'₂).immersion.conormal.obj ≫ φ)) hcsm.symm) (by
        exact conormalRestrictionMap_final_step q u c hcl hterm a0 h0 ha0eq A'₁ A'₂ hA'₁ hA'₂ a b hcommP' hform' hdualN' htransinv hmapexp)))


/-- The restriction equation for the formula map `conormalRestrictionMap`: for charts
`A'` of `f'` and `A` of `f` and a commuting square over the cell, the pullback of `q` along
the chart arrow followed by the conormal square map equals the dual pullback comparison
followed by the formula map on `A'`. -/
@[blueprint "rank_locus_restriction_is_restriction"]
theorem conormalRestrictionMap_isRestriction {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X} {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N)
    {cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f'}
    (u : ∀ A' : ClosedBaseChangeChart f', Pseudofunctor.CoGrothendieck F.toSchPseudofunctor)
    (c : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).obj (u A') ⟶ schemePointObject A'.t)
    (hcl : ∀ A' : ClosedBaseChangeChart f', AlgebraicGeometry.IsClosedImmersion
      (show (u A').base ⟶ A'.T from (c A').base))
    (hterm : ∀ A' : ClosedBaseChangeChart f', Nonempty (IsTerminal (CostructuredArrow.mk (c A'))))
    (a0 : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ u A')
    (h0 : ∀ A' : ClosedBaseChangeChart f', A'.immersion ≫ 𝟙 A'.T = (a0 A').base ≫ (c A').base)
    (ha0eq : ∀ A' : ClosedBaseChangeChart f', (Pseudofunctor.CoGrothendieck.map f).map (a0 A') ≫ c A' =
      conormalCellComponent cell A'.u ≫ A'.arrow) :
    ∀ (A' : ClosedBaseChangeChart f') (A : ClosedBaseChangeChart f)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ A.u)
      (b : schemePointObject A'.t ⟶ schemePointObject A.t)
      (hcomm : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
        ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app A'.u ≫
          (totalModificationComponent cell A'.u).hom) ≫ A'.arrow ≫ b),
      (Scheme.Modules.pullback (show A'.u.base ⟶ A.u.base from a.base)).map (q.map A hA) ≫
          @conormalSquareMap A.u.base A'.u.base A.T A'.T A.immersion A'.immersion
            (show A'.u.base ⟶ A.u.base from a.base)
            (show A'.T ⟶ A.T from b.base)
            (ClosedBaseChangeChart.immersion_closed A)
            (ClosedBaseChangeChart.immersion_closed A') (by
              have hbase :
                  (show A'.u.base ⟶ A.u.base from a.base) ≫
                      (show A.u.base ⟶ A.T from A.arrow.base) =
                    (𝟙 A'.u.base ≫ 𝟙 A'.u.base) ≫
                      (show A'.u.base ⟶ A'.T from A'.arrow.base) ≫
                        (show A'.T ⟶ A.T from b.base) := by
                have h :=
                  congrArg
                    (fun φ => (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map φ)
                    hcomm
                simp only [Functor.map_comp] at h
                exact h
              rw [Category.id_comp, Category.id_comp] at hbase
              exact hbase.symm) =
        (dualPullbackIsoOfIso (show A'.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
          (stackFiniteLocallyFree_trans N a)).hom ≫
          conormalRestrictionMap q u c hcl hterm a0 h0 A' hA' := by
  intro A' A hA' hA a b hcomm
  let A0 : ∀ A' : ClosedBaseChangeChart f', ClosedBaseChangeChart f := fun A' =>
    ⟨A'.T, A'.t, u A', c A', hcl A', hterm A'⟩
  have h0 : ∀ A' : ClosedBaseChangeChart f',
      A'.immersion ≫ (𝟙 A'.T) = (a0 A').base ≫ (A0 A').immersion := by
    intro A'
    have h1 : (a0 A').base ≫ (c A').base = A'.immersion := by
      have h := congrArg (fun φ => φ.base) (ha0eq A')
      change (a0 A').base ≫ (c A').base =
        (conormalCellComponent cell A'.u).base ≫ A'.arrow.base at h
      rw [conormalCellComponent_base] at h
      exact h.trans (Category.id_comp _)
    exact (Category.comp_id _).trans h1.symm
  rw [← conormalCellComponent_eq] at hcomm
  obtain ⟨c₂, hc₂eq, hc₂uniq⟩ := (terminal_arrow_iff A.arrow).1 A.cartesian (u A')
    (c A' ≫ b)
  have ha0c : a0 A' ≫ c₂ = a := by
    obtain ⟨κ, hκ, hκu⟩ := (terminal_arrow_iff A.arrow).1 A.cartesian
      ((Pseudofunctor.CoGrothendieck.map j).obj A'.u)
      ((Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow)
    have hκa : κ = a := (hκu a rfl).symm
    have h2 : (Pseudofunctor.CoGrothendieck.map f).map (a0 A' ≫ c₂) ≫ A.arrow =
        (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow := by
      calc (Pseudofunctor.CoGrothendieck.map f).map (a0 A' ≫ c₂) ≫ A.arrow
        = (Pseudofunctor.CoGrothendieck.map f).map (a0 A') ≫
              ((Pseudofunctor.CoGrothendieck.map f).map c₂ ≫ A.arrow) :=
            (congrArg (· ≫ A.arrow) (Functor.map_comp _ _ _)).trans
              (Category.assoc _ _ _)
        _ = (Pseudofunctor.CoGrothendieck.map f).map (a0 A') ≫ (c A' ≫ b) :=
            congrArg _ hc₂eq
        _ = ((Pseudofunctor.CoGrothendieck.map f).map (a0 A') ≫ c A') ≫ b :=
            (Category.assoc _ _ _).symm
        _ = (conormalCellComponent cell A'.u ≫ A'.arrow) ≫ b :=
            congrArg (· ≫ b) (ha0eq A')
        _ = conormalCellComponent cell A'.u ≫ (A'.arrow ≫ b) :=
            Category.assoc _ _ _
        _ = (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow := by
            rw [← hcomm]
    exact (hκu _ h2).trans hκa
  subst ha0c
  have sqc : IsPullback (A0 A').immersion c₂.base b.base A.immersion :=
    (isPullback_of_terminal_arrows A.arrow A.cartesian (c A') (hterm A') b c₂
      hc₂eq.symm).flip
  have hcommf : A'.immersion ≫ ((𝟙 A'.T) ≫ b.base) =
      ((a0 A').base ≫ c₂.base) ≫ A.immersion :=
    (congrArg (A'.immersion ≫ ·) (Category.id_comp _)).trans (by
      have h := congrArg (fun φ => φ.base) hcomm
      change (a0 A' ≫ c₂).base ≫ A.immersion =
        (conormalCellComponent cell A'.u).base ≫ A'.arrow.base ≫ b.base at h
      rw [conormalCellComponent_base] at h
      have h2 : A'.arrow.base ≫ b.base = (a0 A' ≫ c₂).base ≫ A.immersion :=
        (congrArg (· ≫ b.base) (Category.id_comp A'.arrow.base)).symm.trans h.symm
      exact h2)
  have hform := conormalSurjection_formula_comp q A' (A0 A') A hA' hA (a0 A') (𝟙 _)
    (h0 A') c₂ b hc₂eq sqc hcommf
  show (Scheme.Modules.pullback (a0 A' ≫ c₂).base).map (q.map A hA) ≫ _ =
    (dualPullbackIsoOfIso (a0 A' ≫ c₂).base (N.pullback A.u)
      ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
      (stackFiniteLocallyFree_trans N (a0 A' ≫ c₂))).hom ≫ conormalRestrictionMap q u c hcl hterm a0 h0 A' hA'
  calc (Scheme.Modules.pullback (a0 A' ≫ c₂).base).map (q.map A hA) ≫
        @conormalSquareMap _ _ _ _ _ _ _ _
          (ClosedBaseChangeChart.immersion_closed A)
          (ClosedBaseChangeChart.immersion_closed A')
          (show A'.immersion ≫ b.base = (a0 A' ≫ c₂).base ≫ A.immersion from
            (congrArg (A'.immersion ≫ ·) (Category.id_comp _).symm).trans
              ((congrArg (A'.immersion ≫ ·) (Category.id_comp _)).trans
                ((congrArg (A'.immersion ≫ ·) (Category.comp_id _).symm).trans (by
                  have h := congrArg (fun φ => φ.base) hcomm
                  change (a0 A' ≫ c₂).base ≫ A.immersion =
                    (conormalCellComponent cell A'.u).base ≫
                      A'.arrow.base ≫ b.base at h
                  rw [conormalCellComponent_base] at h
                  have h2 : A'.arrow.base ≫ b.base = (a0 A' ≫ c₂).base ≫ A.immersion :=
                    (congrArg (· ≫ b.base) (Category.id_comp A'.arrow.base)).symm.trans
                      h.symm
                  exact (congrArg (A'.immersion ≫ ·) (Category.comp_id _)).trans h2))))
    = (dualPullbackIsoOfIso (a0 A' ≫ c₂).base (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
          (stackFiniteLocallyFree_trans N (a0 A' ≫ c₂))).hom ≫
        ((dualPullbackIsoOfIso (a0 A' ≫ c₂).base (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
          (stackFiniteLocallyFree_trans N (a0 A' ≫ c₂))).inv ≫
        (Scheme.Modules.pullback (a0 A' ≫ c₂).base).map (q.map A hA) ≫
        @conormalSquareMap _ _ _ _ _ _ _ _
          (ClosedBaseChangeChart.immersion_closed A)
          (ClosedBaseChangeChart.immersion_closed A') hcommf) :=
      (Category.id_comp _).symm.trans
        ((congrArg (· ≫ _) (Iso.hom_inv_id _).symm).trans (Category.assoc _ _ _))
    _ = (dualPullbackIsoOfIso (a0 A' ≫ c₂).base (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
          (stackFiniteLocallyFree_trans N (a0 A' ≫ c₂))).hom ≫ conormalRestrictionMap q u c hcl hterm a0 h0 A' hA' :=
      congrArg _ hform

/-- **Restriction of a conormal surjection along a representable open immersion.** Given a
conormal surjection `q` of a closed immersion `f : F ⟶ X`, a representable open immersion
`j : F' ⟶ F`, a closed immersion `f' : F' ⟶ X` and an isomorphism from `j` followed by `f` to
`f'`, the restriction of `q` along `j` exists: on each smooth chart of `f'` it is the pullback
of `q` from a chart of `f` over the same test scheme, followed by the conormal square map of
the open immersion chart arrow, which is an isomorphism. -/
@[blueprint "rank_locus_restriction_construction"]
theorem StackConormalSurjection.exists_isRestriction_of_openImmersion
    {F' F X : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom F' F} {f : StackInGroupoids.Hom F X}
    {f' : StackInGroupoids.Hom F' X} {N : StackFiniteLocallyFreeModule F}
    (q : StackConormalSurjection f N)
    (hf : IsClosedImmersion f) (hf' : IsClosedImmersion f')
    (hj : representableOpenImmersion _ _ j)
    (cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f') :
    ∃ q' : StackConormalSurjection f' (stackFiniteLocallyFree_pullback j N),
      ∀ (A' : ClosedBaseChangeChart f') (A : ClosedBaseChangeChart f)
        (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
        (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ A.u)
        (b : schemePointObject A'.t ⟶ schemePointObject A.t)
        (hcomm : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app A'.u ≫
            (totalModificationComponent cell A'.u).hom) ≫ A'.arrow ≫ b),
        (Scheme.Modules.pullback (show A'.u.base ⟶ A.u.base from a.base)).map (q.map A hA) ≫
            @conormalSquareMap A.u.base A'.u.base A.T A'.T A.immersion A'.immersion
              (show A'.u.base ⟶ A.u.base from a.base)
              (show A'.T ⟶ A.T from b.base)
              (ClosedBaseChangeChart.immersion_closed A)
              (ClosedBaseChangeChart.immersion_closed A') (by
                have hbase :
                    (show A'.u.base ⟶ A.u.base from a.base) ≫
                        (show A.u.base ⟶ A.T from A.arrow.base) =
                      (𝟙 A'.u.base ≫ 𝟙 A'.u.base) ≫
                        (show A'.u.base ⟶ A'.T from A'.arrow.base) ≫
                          (show A'.T ⟶ A.T from b.base) := by
                  have h :=
                    congrArg
                      (fun φ => (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map φ)
                      hcomm
                  simp only [Functor.map_comp] at h
                  exact h
                rw [Category.id_comp, Category.id_comp] at hbase
                exact hbase.symm) =
          (dualPullbackIsoOfIso (show A'.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
            (stackFiniteLocallyFree_trans N a)).hom ≫ q'.map A' hA' := by
  have hex : ∀ A' : ClosedBaseChangeChart f',
      ∃ (u : Pseudofunctor.CoGrothendieck F.toSchPseudofunctor)
        (c : (Pseudofunctor.CoGrothendieck.map f).obj u ⟶ schemePointObject A'.t)
        (a0 : (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ u),
        AlgebraicGeometry.IsClosedImmersion (show u.base ⟶ A'.T from c.base) ∧
          Nonempty (IsTerminal (CostructuredArrow.mk c)) ∧
          (Pseudofunctor.CoGrothendieck.map f).map a0 ≫ c =
            conormalCellComponent cell A'.u ≫ A'.arrow ∧
          IsOpenImmersion a0.base := by
    intro A'
    obtain ⟨u, c, hcl, hterm⟩ := exists_terminal_arrow_of_isClosedImmersion hf A'.t
    obtain ⟨a0, ha0eq, ha0open⟩ :=
      exists_openImmersion_cell_factorisation cell hj A' hterm
    exact ⟨u, c, a0, hcl, hterm, ha0eq, ha0open⟩
  choose u c a0 hcl hterm ha0eq ha0open using hex
  let A0 : ∀ A' : ClosedBaseChangeChart f', ClosedBaseChangeChart f := fun A' =>
    ⟨A'.T, A'.t, u A', c A', hcl A', hterm A'⟩
  have hcomm0 : ∀ A' : ClosedBaseChangeChart f',
      A'.immersion ≫ (𝟙 A'.T) = (a0 A').base ≫ (A0 A').immersion := by
    intro A'
    have h1 : (a0 A').base ≫ (c A').base = A'.immersion := by
      have h := congrArg (fun φ => φ.base) (ha0eq A')
      change (a0 A').base ≫ (c A').base =
        (conormalCellComponent cell A'.u).base ≫ A'.arrow.base at h
      rw [conormalCellComponent_base] at h
      exact h.trans (Category.id_comp _)
    exact (Category.comp_id _).trans h1.symm
  refine ⟨⟨conormalRestrictionMap q u c hcl hterm a0 hcomm0, ?_, ?_⟩, ?_⟩
  · intro A' hA'
    haveI : IsOpenImmersion (a0 A').base := ha0open A'
    haveI : IsIso (@conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'))
        (ClosedBaseChangeChart.immersion_closed A') (hcomm0 A')) :=
      @HodgeAtoms.conormalSquareMap_isIso_of_openImmersion _ _ _ (a0 A').base
        (A0 A').immersion A'.immersion (ha0open A')
        (ClosedBaseChangeChart.immersion_closed (A0 A'))
        (ClosedBaseChangeChart.immersion_closed A') (hcomm0 A')
    haveI : Epi (q.map (A0 A') hA') := q.epi (A0 A') hA'
    have hpb : Epi ((Scheme.Modules.pullback (a0 A').base).map (q.map (A0 A') hA')) :=
      schemeModulesPullback_map_epi _ _
    have hz : Epi (@conormalSquareMap _ _ _ _ _ _ _ _
        (ClosedBaseChangeChart.immersion_closed (A0 A'))
        (ClosedBaseChangeChart.immersion_closed A') (hcomm0 A')) :=
      IsIso.epi_of_iso _
    have hx : Epi (dualPullbackIsoOfIso (a0 A').base (N.pullback (u A'))
        ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
        (stackFiniteLocallyFree_trans N (a0 A'))).inv := by
      constructor
      intro Z g h hg
      have h2 := congrArg (fun φ => (dualPullbackIsoOfIso (a0 A').base (N.pullback (u A'))
        ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
        (stackFiniteLocallyFree_trans N (a0 A'))).hom ≫ φ) hg
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
      exact h2
    show Epi ((dualPullbackIsoOfIso (a0 A').base (N.pullback (u A'))
        ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
        (stackFiniteLocallyFree_trans N (a0 A'))).inv ≫
      (Scheme.Modules.pullback (a0 A').base).map (q.map (A0 A') hA') ≫
      @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed (A0 A'))
        (ClosedBaseChangeChart.immersion_closed A') (hcomm0 A'))
    exact epi_comp' hx (epi_comp' hpb hz)
  · exact conormalRestrictionMap_naturality q u c hcl hterm a0 hcomm0 ha0eq
  · exact conormalRestrictionMap_isRestriction q u c hcl hterm a0 hcomm0 ha0eq

end HodgeAtoms.Stack
