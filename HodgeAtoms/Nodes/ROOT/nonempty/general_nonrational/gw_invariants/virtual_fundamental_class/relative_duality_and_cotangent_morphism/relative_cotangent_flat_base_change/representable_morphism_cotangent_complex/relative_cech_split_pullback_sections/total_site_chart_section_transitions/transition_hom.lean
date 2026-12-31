module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.face_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

variable {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}

/-- An arrow of the total site between degree charts gives a section pair along its degree map. -/
theorem exists_pair_of_arrow {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor}
    (r : (SimplicialSpaceEtaleSite.degreeInclusion D m).obj V ⟶
      (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W) (hr : r.hom.right = φ) :
    ∃ p : SpacePair (D.map φ) W V, p.1 = r.hom.left := by
  apply exists_spacePair (D.map φ) W V r.hom.left
  have hw : r.hom.left ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W).obj.hom =
      ((SimplicialSpaceEtaleSite.degreeInclusion D m).obj V).obj.hom ≫ D.map r.hom.right :=
    r.hom.w
  rw [hr] at hw
  exact congrArg (fun k => k.hom) hw

/-- A section pair along a degree map gives an arrow of the total site between degree charts. -/
theorem exists_arrow_of_pair {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor}
    (p : SpacePair (D.map φ) W V) :
    ∃ r : (SimplicialSpaceEtaleSite.degreeInclusion D m).obj V ⟶
      (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W,
      r.hom.right = φ ∧ r.hom.left = p.1 := by
  refine ⟨ObjectProperty.homMk ⟨p.1, φ, ?_⟩, rfl, rfl⟩
  apply ObjectProperty.hom_ext
  exact spacePair_comm (D.map φ) p

/-- The transition maps between the pullbacks of the degree restrictions to a space over two
degrees, with their value on pulled-back sections. -/
theorem exists_transitionHom
    (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ D.obj m)
    (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q') :
    ∃ t : (spModPb q').obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj K) ⟶
        (spModPb q).obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj K),
      (∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor)
          (U : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor)
          (r : (SimplicialSpaceEtaleSite.degreeInclusion D m).obj V ⟶
            (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W) (_ : r.hom.right = φ)
          (s : SpacePair q V U) (s' : SpacePair q' W U) (_ : s.1 ≫ r.hom.left = s'.1)
          (x : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))),
        t.val.app (op U) (pairPull q' _ s' (degreeSec n K W x)) =
          pairPull q _ s (degreeSec m K V (K.val.map r.op x))) ∧
      (simplicialFaceCartesian φ K → IsIso t) := by
  obtain ⟨τ, hτ, hi⟩ := exists_faceTransition (D := D) φ
  refine ⟨(spCongr h.symm).hom.app _ ≫ (spCompIso q (D.map φ)).hom.app _ ≫
    (spModPb q).map (τ.app K), ?_, fun hc => ?_⟩
  · intro W V U r hr s s' hs x
    obtain ⟨p, hp⟩ := exists_pair_of_arrow φ r hr
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : SpacePair (q ≫ D.map φ) W U, s₀.1 = s'.1 := by
      subst h
      exact ⟨s', rfl⟩
    have h₁ := pairPull_congr h.symm ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj K)
      s' s₀ hs₀.symm (degreeSec n K W x)
    have h₂ := pairPull_comp q (D.map φ)
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj K) s p s₀
      ((congrArg (s.1 ≫ ·) hp).trans (hs.trans hs₀.symm)) (degreeSec n K W x)
    have h₃ := pairPull_naturality q (τ.app K) s
      (pairPull (D.map φ) ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj K) p
        (degreeSec n K W x))
    have h₄ := hτ K W V r hr p hp.symm x
    refine (congrArg (fun z => ((spModPb q).map (τ.app K)).val.app (op U)
      (((spCompIso q (D.map φ)).hom.app _).val.app (op U) z)) h₁).trans ?_
    refine (congrArg (((spModPb q).map (τ.app K)).val.app (op U)) h₂).trans ?_
    exact h₃.trans (congrArg (pairPull q _ s) h₄)
  · have := hi K hc
    infer_instance

end HodgeAtoms.Stack
