module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.section_incl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalInclAtPoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleStack
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.point_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.section_line_base_change

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The inclusion of the tautological line at a point of `P(F)` is the inclusion at the section
followed by the comparison of the test module with the pullback of `F`. -/
theorem tautologicalInclAtPoint_eq {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    tautologicalInclAtPoint Y hY F hF y =
      schemeTautologicalInclAtSection (T := y.base)
          (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
            (projectiveBundlePoint (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)))
          (stackProjTestSection Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).1
          (stackProjTestSection Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y).2 ≫
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF
          (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y)).hom.hom :=
  (schemeTautologicalInclAtSection_comp _ _ _ _).symm

/-- The inclusion of the tautological line at a section, followed by an isomorphism, is a
monomorphism. -/
theorem mono_schemeTautologicalInclAtSection_comp {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (s : T ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent E).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent E).obj = 𝟙 T)
    {G : T.Modules} (g : E.obj ⟶ G) (hg : IsIso g) :
    Mono (schemeTautologicalInclAtSection E s hs ≫ g) := by
  have h := @mono_comp _ _ _ _ _ _ (sectionIncl_mono E s hs) g (IsIso.mono_of_iso g)
  rw [schemeTautologicalInclAtSection_comp]
  simpa only [Category.assoc] using h

/-- The inclusion of the tautological line at a point of `P(F)`, as a morphism of finite locally
free sheaves, is a monomorphism. -/
theorem mono_homMk_tautologicalInclAtPoint {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)
    {G : FiniteLocallyFreeSheaf y.base}
    (i : tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y ⟶ G)
    (hG : G = F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y))
    (hi : i.hom ≫ (eqToHom hG).hom = tautologicalInclAtPoint Y hY F hF y) :
    Mono i := by
  let x := stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y
  let σ := stackProjTestSection Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y
  have h₂ : Mono (tautologicalInclAtPoint Y hY F hF y) :=
    (congrArg (fun f => Mono f) (tautologicalInclAtPoint_eq Y hY F hF y)).mpr
      (mono_schemeTautologicalInclAtSection_comp (T := y.base)
        (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)) σ.1 σ.2
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom.hom
        ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x)).isIso_hom)
  have h₄ : Mono (i.hom ≫ (eqToHom hG).hom) := by rw [hi]; exact h₂
  have h₅ : Mono i.hom := mono_of_mono i.hom (eqToHom hG).hom
  exact (Scheme.Modules.isFiniteLocallyFree y.base).ι.mono_of_mono_map h₅

/-- Let `s` be a section of the projective bundle of `F ⊗ L` at a point `x` of `Y` and `s'` its
image in the projective bundle of `F`. The line at `s` is the line at `s'` tensored with `L`,
compatibly with the inclusions in `F ⊗ L`. -/
theorem tautologicalLine_tensorIso_of_sections {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_tensor F L).pullback x).rank t = ρ)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (s : x.base ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) (projectiveBundlePoint x))).obj)
    (hs : s ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) (projectiveBundlePoint x))).obj = 𝟙 x.base)
    (s' : x.base ⟶ Scheme.Modules.projectiveBundle (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))).obj)
    (hs' : s' ≫ Scheme.Modules.projectiveBundleπ (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))).obj = 𝟙 x.base)
    (hss : s ≫ (stackProjectiveBundleTwistPointIso Y hY F hF L hL x).hom = s')
    (i : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) (projectiveBundlePoint x))))) ⟶ F.pullback x ⊗ L.pullback x)
    (hi : i.hom = schemeTautologicalInclAtSection (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) (projectiveBundlePoint x)) s hs ≫
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
        (stackFiniteLocallyFree_tensor F L) hFL x).hom.hom)
    (i' : (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))))) ⟶ F.pullback x)
    (hi' : i'.hom = schemeTautologicalInclAtSection (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)) s' hs' ≫
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom.hom) :
    ∃ k : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) (projectiveBundlePoint x))))) ≅
      (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
        (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))))) ⊗ L.pullback x,
      i = k.hom ≫ i' ▷ L.pullback x := by
  let EL := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale L)
    (stackFiniteLocallyFree_toEtale_hasRank hY L 1 hL) (projectiveBundlePoint x)
  let j : (FiniteLocallyFreeSheaf.pullback s).obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) (projectiveBundlePoint x))))) ⟶ (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) (projectiveBundlePoint x)) :=
    ObjectProperty.homMk (schemeTautologicalInclAtSection _ s hs)
  let j' : (FiniteLocallyFreeSheaf.pullback s').obj ((InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x))))) ⟶ (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)) :=
    ObjectProperty.homMk (schemeTautologicalInclAtSection _ s' hs')
  have e := stackProjectiveBundleTwistPointIso_eq_scheme Y hY F hF L hL x
  have h₀ := schemeTensorTwistPointIso_lineTensor (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)) EL (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) (projectiveBundlePoint x)) _ _ s hs s'
    ((congrArg (fun m => s ≫ m.hom) e).symm.trans hss) hs' j rfl j' rfl
  rw [stackProjectiveBundleTestModuleTensorIso_eq] at h₀
  obtain ⟨k, hk⟩ := exists_tensorIso_of_comparison
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x)
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x)
    (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
      (stackFiniteLocallyFree_tensor F L) hFL x) j j' h₀
  have q : i = j ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
      (stackFiniteLocallyFree_tensor F L) hFL x).hom := ObjectProperty.hom_ext _ hi
  have q' : i' = j' ≫ (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom :=
    ObjectProperty.hom_ext _ hi'
  subst q q'
  exact ⟨k, hk⟩

/-- At the point of the projective bundle of `F ⊗ L` given by a scheme `T`, an object `ξ` of `Y`
over `T` and a section `σ`, the tautological line is that of the projective bundle of `F` at the
image section, tensored with `L`, compatibly with the inclusions in `F ⊗ L`. -/
theorem tautologicalLine_tensorIso_at_point {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (hFL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_tensor F L).pullback x).rank t = ρ)
    (T : Scheme.{u}) (ξ : Y.X.toSchPseudofunctor.obj ⟨op T⟩)
    (σ : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L)) (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL)).obj (op ⟨T, ξ⟩))
    (i : tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L)) (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩ ⟶
      F.pullback ⟨T, ξ⟩ ⊗ L.pullback ⟨T, ξ⟩)
    (hi : i.hom = tautologicalInclAtPoint Y hY (stackFiniteLocallyFree_tensor F L) hFL ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩)
    (i' : tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
        ⟨T, ⟨ξ, ⟨⟨(stackProjectiveBundleTwistSectionsIso Y hY F hF L hL).hom.app (op ⟨T, ξ⟩) σ⟩⟩⟩⟩ ⟶
      F.pullback ⟨T, ξ⟩)
    (hi' : i'.hom = tautologicalInclAtPoint Y hY F hF
      ⟨T, ⟨ξ, ⟨⟨(stackProjectiveBundleTwistSectionsIso Y hY F hF L hL).hom.app (op ⟨T, ξ⟩) σ⟩⟩⟩⟩) :
    ∃ k : tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F L)) (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_tensor F L) ρ hFL) ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩ ≅
        tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
          ⟨T, ⟨ξ, ⟨⟨(stackProjectiveBundleTwistSectionsIso Y hY F hF L hL).hom.app
            (op ⟨T, ξ⟩) σ⟩⟩⟩⟩ ⊗ L.pullback ⟨T, ξ⟩,
      i = k.hom ≫ i' ▷ L.pullback ⟨T, ξ⟩ := by
  let σ' := (stackProjectiveBundleTwistSectionsIso Y hY F hF L hL).hom.app (op ⟨T, ξ⟩) σ
  exact tautologicalLine_tensorIso_of_sections Y hY F hF L hL hFL ⟨T, ξ⟩ σ.1 σ.2 σ'.1 σ'.2
    (stackProjectiveBundleTwistSectionsIso_hom_app_val Y hY F hF L hL ⟨T, ξ⟩ σ).symm
    i (hi.trans (tautologicalInclAtPoint_eq Y hY (stackFiniteLocallyFree_tensor F L) hFL ⟨T, ⟨ξ, ⟨⟨σ⟩⟩⟩⟩))
    i' (hi'.trans (tautologicalInclAtPoint_eq Y hY F hF ⟨T, ⟨ξ, ⟨⟨σ'⟩⟩⟩⟩))

end HodgeAtoms.Stack
