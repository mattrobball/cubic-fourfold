module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.linebundle
public import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeZero.FibreEulerCharacteristic
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.PushforwardTwist
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.BaseFieldInvariance
import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Stacks.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- The Euler characteristic of a sheaf on a geometric fibre is the value of the fibre Euler
characteristic function at the image point. -/
theorem eulerCharacteristic_geometricFibre {Z H : Scheme.{u}} (g : Z ⟶ H) [IsProper g]
    (F : Z.Modules) [F.IsFinitePresentation] (K : Type u) [Field K]
    (t : Spec (.of K) ⟶ H) {ZK : Scheme.{u}} (g' : ZK ⟶ Z) (f' : ZK ⟶ Spec (.of K))
    (h : IsPullback g' f' g t) [IsProper f'] (G : ZK.Modules)
    [Stacks.Root.SheafOfModules.IsCoherent G] (eG : (Scheme.Modules.pullback g').obj F ≅ G)
    (pt : Spec (.of K)) :
    @eulerCharacteristic K _ ZK f' _ G _ = fibreCoherentEulerCharacteristic g F (t pt) := by
  obtain ⟨x, φ, rfl⟩ : ∃ (x : H) (φ : H.residueField x ⟶ CommRingCat.of K),
      t = Spec.map φ ≫ H.fromSpecResidueField x :=
    ⟨_, _, ((Scheme.SpecToEquivOfField K H).symm_apply_apply t).symm⟩
  have hpt : (Spec.map φ ≫ H.fromSpecResidueField x) pt = x := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [hpt]
  let : Algebra (H.residueField x) K := φ.hom.toAlgebra
  have hk : g' ≫ g = (f' ≫ Spec.map φ) ≫ H.fromSpecResidueField x := by
    rw [h.w, Category.assoc]
  set k : ZK ⟶ g.fiber x := pullback.lift g' (f' ≫ Spec.map φ) hk with hkdef
  have hk₁ : k ≫ g.fiberι x = g' := pullback.lift_fst _ _ _
  have hk₂ : k ≫ g.fiberToSpecResidueField x = f' ≫ Spec.map φ := pullback.lift_snd _ _ _
  have h' : IsPullback k f' (g.fiberToSpecResidueField x)
      (specMapAlgebraMap (H.residueField x) K) := by
    refine IsPullback.of_right (h₁₂ := g.fiberι x) (v₁₃ := g)
      (h₂₂ := H.fromSpecResidueField x) ?_ hk₂ (IsPullback.of_hasPullback _ _)
    rw [hk₁]
    exact h
  have : IsProper (g.fiberToSpecResidueField x) :=
    inferInstanceAs (IsProper (pullback.snd g (H.fromSpecResidueField x)))
  have : Stacks.Root.SheafOfModules.IsCoherent
      ((Scheme.Modules.pullback (g.fiberι x)).obj F) := by
    have := (CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation F
      inferInstance).1
    have := (CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation F
      inferInstance).2
    exact Stacks.Chow.fiberModule_isCoherent g F x
  have e : (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback (g.fiberι x)).obj F) ≅ G :=
    (Scheme.Modules.pullbackComp k (g.fiberι x)).app F ≪≫
      (Scheme.Modules.pullbackCongr hk₁).app F ≪≫ eG
  have h1 := eulerCharacteristic_baseChange_field (H.residueField x) K k f'
    (g.fiberToSpecResidueField x) h' ((Scheme.Modules.pullback (g.fiberι x)).obj F)
  have : Stacks.Root.SheafOfModules.IsCoherent
      ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback (g.fiberι x)).obj F)) :=
    isCoherent_pullback_of_isPullback_specMapAlgebraMap (H.residueField x) K k f'
      (g.fiberToSpecResidueField x) h' _
  exact (h1.trans (eulerCharacteristic_eq_of_iso K f' e)).symm

/-- The Euler characteristic of a twist of the direct image of the structure sheaf of a closed
subscheme is the Euler characteristic of a line bundle on the subscheme. -/
theorem eulerCharacteristic_twistedSheaf_pushforward_unit (K : Type u) [Field K]
    {ZK X : Scheme.{u}} (e : ZK ⟶ X) [IsClosedImmersion e] (p : X ⟶ Spec (.of K)) [IsProper p]
    [IsLocallyNoetherian X] (A B : InvertibleSheaf X) (a b : ℕ)
    (hup : Stacks.Root.SheafOfModules.IsCoherent (twistedSheaf
      ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit ZK.ringCatSheaf))
      ![A.obj, B.obj] ![(a : ℤ), (b : ℤ)]))
    [Stacks.Root.SheafOfModules.IsCoherent (InvertibleSheaf.tensorProduct
      (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj A) a)
      (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj B) b)).obj] :
    @eulerCharacteristic K _ X p _ (twistedSheaf
        ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit ZK.ringCatSheaf))
        ![A.obj, B.obj] ![(a : ℤ), (b : ℤ)]) hup =
      @eulerCharacteristic K _ ZK (e ≫ p) _ (InvertibleSheaf.tensorProduct
        (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj A) a)
        (TauCeti.tensorPow ((InvertibleSheaf.pullback e).obj B) b)).obj _ := by
  have : IsLocallyNoetherian ZK := LocallyOfFiniteType.isLocallyNoetherian e
  set A' := (InvertibleSheaf.pullback e).obj A with hA'
  set B' := (InvertibleSheaf.pullback e).obj B with hB'
  have hfun : (fun j => (Scheme.Modules.pullback e).obj (![A.obj, B.obj] j)) =
      ![A'.obj, B'.obj] := by
    funext j
    fin_cases j
    · exact (InvertibleSheaf.pullback_obj_obj e A).symm
    · exact (InvertibleSheaf.pullback_obj_obj e B).symm
  have hinv : ∀ j, Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible ZK.presheaf
      ZK.ringCatSheaf.property ((Scheme.Modules.pullback e).obj (![A.obj, B.obj] j)) := by
    intro j
    rw [congrFun hfun j]
    exact stacksIsInvertiblePair ZK A' B' j
  have key : ∀ (L L' : Fin 2 → ZK.Modules)
      [∀ j, Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible ZK.presheaf
        ZK.ringCatSheaf.property (L j)]
      [∀ j, Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible ZK.presheaf
        ZK.ringCatSheaf.property (L' j)], L = L' →
      Nonempty (twistedSheaf (SheafOfModules.unit ZK.ringCatSheaf) L ![(a : ℤ), (b : ℤ)] ≅
        twistedSheaf (SheafOfModules.unit ZK.ringCatSheaf) L' ![(a : ℤ), (b : ℤ)]) := by
    intro L L' _ _ h
    subst h
    exact ⟨Iso.refl _⟩
  obtain ⟨c₁⟩ := key _ _ hfun
  obtain ⟨c₂⟩ := nonempty_bihomogeneousTwist_unit_iso A' B' a b
  have c : twistedSheaf (SheafOfModules.unit ZK.ringCatSheaf)
        (fun j => (Scheme.Modules.pullback e).obj (![A.obj, B.obj] j)) ![(a : ℤ), (b : ℤ)] ≅
      (InvertibleSheaf.tensorProduct (TauCeti.tensorPow A' a) (TauCeti.tensorPow B' b)).obj :=
    c₁ ≪≫ twistedSheafNatIso ZK _ A' B' a b ≪≫ c₂
  have hdown : Stacks.Root.SheafOfModules.IsCoherent (twistedSheaf
      (SheafOfModules.unit ZK.ringCatSheaf)
      (fun j => (Scheme.Modules.pullback e).obj (![A.obj, B.obj] j)) ![(a : ℤ), (b : ℤ)]) :=
    twistedSheaf_isCoherent _ _ _
  rw [eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion K e p ![A.obj, B.obj]
    (SheafOfModules.unit ZK.ringCatSheaf) ![(a : ℤ), (b : ℤ)] hup hdown]
  exact eulerCharacteristic_eq_of_iso K (e ≫ p) c

end HodgeAtoms.BihomogeneousHilbert
