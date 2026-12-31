module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.scale_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.matrix_iso
public section
open AlgebraicGeometry CategoryTheory Scheme.Modules
namespace HodgeAtoms
variable {A B C D S : Scheme.{0}} {π : A ⟶ B} {y : A ⟶ S} {c : B ⟶ C} {p : S ⟶ D}
  {M : C.Modules} {N : D.Modules} {T : B.Modules} {U : S.Modules}
  {J : Type} [Fintype J] {L : J → B.Modules}

/-- The comparison between a sum of line frames and a frame on a
composite pullback is independent of the chosen lift of a point when
their transitions on corresponding vectors have reciprocal factors. -/
theorem seidelFrameAgreement
    (e : (pullback (π ≫ c)).obj M ≅ (pullback (y ≫ p)).obj N)
    (g : (pullback π).obj T ≅ (pullback y).obj ((pullback p).obj N))
    (l : ∀ a, (pullback π).obj (L a) ≅ (pullback y).obj U)
    (i : ∀ a, L a ⟶ T) (r : ∀ a, T ⟶ L a) (hr : ∑ a, r a ≫ i a = 𝟙 _)
    (j : J → (U ⟶ (pullback p).obj N))
    (hg : ∀ a, (pullback π).map (i a) ≫ g.hom = (l a).hom ≫ (pullback y).map (j a))
    (u v : S ⟶ A) {x : S ⟶ B} (hu : u ≫ π = x) (hv : v ≫ π = x)
    (yu : u ≫ y = 𝟙 S) (yv : v ≫ y = 𝟙 S)
    (xu : u ≫ π ≫ c = x ≫ c) (xv : v ≫ π ≫ c = x ≫ c)
    (pu : u ≫ y ≫ p = p) (pv : v ≫ y ≫ p = p)
    (d : (pullback p).obj N ⟶ (pullback p).obj N)
    (he : (pointedFrameValue e u xu pu).hom = (pointedFrameValue e v xv pv).hom ≫ d)
    (s t : J → Γ(S, ⊤)) (hst : ∀ a, s a * t a = 1)
    (hd : ∀ a, j a ≫ d = globalSectionsSmul U (s a) ≫ j a)
    (hl : ∀ a, (pointedFrameValue (l a) v hv yv).hom =
      (pointedFrameValue (l a) u hu yu).hom ≫ globalSectionsSmul _ (t a)) :
    let F := g ≪≫ (pullbackComp y p).app N ≪≫ e.symm ≪≫ ((pullbackComp π c).app M).symm
    (pointedFrameValue F u hu hu).hom = (pointedFrameValue F v hv hv).hom := by
  intro F
  have dm : IsIso d := by
    have h : d = (pointedFrameValue e v xv pv).inv ≫ (pointedFrameValue e u xu pu).hom := by
      rw [he, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  refine seidelMatrixExt (A := fun a => (pullback x).obj (L a))
    (fun a => (pullback x).map (i a)) (fun a => (pullback x).map (r a)) ?_ ?_
  · simp_rw [← Functor.map_comp, ← Functor.map_sum, hr]
    exact (pullback x).map_id _
  intro a
  apply (cancel_mono ((pullbackComp x c).app M).hom).mp
  apply seidelScaleCancel _ _ (pointedFrameValue e v xv pv) d (j a)
    ((pointedFrameValue (l a) u hu yu).hom ≫ (pullbackId S).hom.app U) _ _ (hst a) _ _ (hd a)
  · rw [← he, Category.assoc, Category.assoc, Category.assoc]
    exact seidelBasisFrameValue e g (l a) _ _ (hg a) u hu yu xu pu
  · have h := seidelBasisFrameValue e g (l a) _ _ (hg a) v hv yv xv pv
    rw [hl, Category.assoc, globalSectionsSmul_naturality_assoc] at h
    rw [Category.assoc, Category.assoc, Category.assoc]
    exact h

end HodgeAtoms
