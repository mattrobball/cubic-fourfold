module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.sheaf_stalk_comparison.stalk_localization_comparison
public import Hironaka.Manifold.Snc.Spreading
public import Hironaka.Algebra.RegularSmooth.Stalk
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace KaehlerDifferential


/-- For every scheme over `Spec ℂ`, the stalk of the project's actual sheaf of
relative Kähler differentials is the module of Kähler differentials of the local
ring, and this identification carries germs of the sheaf derivation to the
universal derivation of germs. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.sheaf_stalk_comparison"]
theorem sheaf_stalk_comparison
    (X : Scheme) (f : X ⟶ Spec (.of ℂ)) (x : X)
    (V : X.Opens) (hx : x ∈ V) {ι : Type} [Finite ι]
    (F : ι → Γ(X, V))
    (h : ∃ b : Module.Basis ι (@TopCat.Presheaf.stalk RingCat _ _ _ X.ringCatSheaf.obj x)
        (@TopCat.Presheaf.stalk Ab _ _ _
          ((Scheme.Modules.toPresheafOfModules X).obj (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ)).presheaf x),
      ∀ j, b j = @TopCat.Presheaf.germ Ab _ _ _
        ((Scheme.Modules.toPresheafOfModules X).obj (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ)).presheaf V x hx
        ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := op V) (F j))) :
    ∃ b : Module.Basis ι (X.presheaf.stalk x)
        (@KaehlerDifferential ℂ (X.presheaf.stalk x) _ _ (f.stalkAlgebra x)),
      ∀ j, b j = (@D ℂ (X.presheaf.stalk x) _ _ (f.stalkAlgebra x))
        (X.presheaf.germ V x hx (F j)) := by
  classical
  let M : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (Scheme.Modules.toPresheafOfModules X).obj (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ)
  let : Module (X.presheaf.stalk x) (@TopCat.Presheaf.stalk Ab _ _ _ M.presheaf x) :=
    inferInstance
  let : Module (@TopCat.Presheaf.stalk RingCat _ _ _ X.ringCatSheaf.obj x)
      (@TopCat.Presheaf.stalk Ab _ _ _ M.presheaf x) := by
    change Module (@TopCat.Presheaf.stalk RingCat _ _ _ X.ringCatSheaf.obj x)
      (@TopCat.Presheaf.stalk Ab _ _ _
        (show PresheafOfModules X.ringCatSheaf.obj from M).presheaf x)
    infer_instance
  let α := preservesColimitIso (forget₂ CommRingCat RingCat)
    ((OpenNhds.inclusion x).op ⋙ X.presheaf)
  let e : ((@TopCat.Presheaf.stalk RingCat _ _ _ X.ringCatSheaf.obj x)) ≃+* (X.presheaf.stalk x) :=
    α.symm.ringCatIsoToRingEquiv
  have he (U : X.Opens) (hxU : x ∈ U) (a : Γ(X, U)) :
      e (TopCat.Presheaf.germ X.ringCatSheaf.obj U x hxU a) = X.presheaf.germ U x hxU a := by
    change (CategoryTheory.Limits.colimit.ι (((OpenNhds.inclusion x).op ⋙ X.presheaf) ⋙
      forget₂ CommRingCat RingCat) (op ⟨U, hxU⟩) ≫ α.inv) a = _
    rw [ι_preservesColimitIso_inv]
    rfl
  have hsmul (r : (@TopCat.Presheaf.stalk RingCat _ _ _ X.ringCatSheaf.obj x)) (m : (@TopCat.Presheaf.stalk Ab _ _ _ M.presheaf x)) :
      e r • m = r • m := by
    obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.ringCatSheaf.obj r
    obtain ⟨W, hWU, hxW, b, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq M.presheaf m hxU
    rw [← TopCat.Presheaf.germ_res_apply X.ringCatSheaf.obj (homOfLE hWU) x hxW a]
    erw [he]
    change X.presheaf.germ W x hxW (X.presheaf.map (homOfLE hWU).op a) •
        TopCat.Presheaf.germ M.presheaf W x hxW b =
      TopCat.Presheaf.germ X.ringCatSheaf.obj W x hxW (X.presheaf.map (homOfLE hWU).op a) •
        TopCat.Presheaf.germ M.presheaf W x hxW b
    exact (M.germ_smul (R := X.presheaf) x W hxW
      (X.presheaf.map (homOfLE hWU).op a) b).symm.trans
        (PresheafOfModules.germ_ringCat_smul
          (show PresheafOfModules X.ringCatSheaf.obj from M) x W hxW
          (X.presheaf.map (homOfLE hWU).op a) b)
  let := f.stalkAlgebra x
  obtain ⟨b, hb⟩ := h
  change Module.Basis ι (@TopCat.Presheaf.stalk RingCat _ _ _ X.ringCatSheaf.obj x)
    (@TopCat.Presheaf.stalk Ab _ _ _ M.presheaf x) at b
  obtain ⟨E, hE⟩ := stalk_localization_comparison X f x
  refine ⟨(b.mapCoeffs e hsmul).map E, ?_⟩
  intro j
  rw [Module.Basis.map_apply, Module.Basis.mapCoeffs_apply]
  exact (congrArg E (hb j)).trans (hE V hx (F j))

/-- Affine spreading for an actual closed subscheme and the project's actual
relative Kähler differential sheaves. The given germs determine the local
frames and ideal generators. A common affine neighborhood and representatives
of those same germs are outputs. The affine frames are in the actual relative
Kähler differential sheaves, with their actual restricted sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread"]
theorem affine_spread
    (Y W : Scheme) (f : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f] [QuasiCompact f]
    (i : W ⟶ Y) [IsClosedImmersion i]
    (p : Spec (.of ℂ) ⟶ W) (hp : p ≫ i ≫ f = 𝟙 _)
    (n m : ℕ)
    (hn : ringKrullDim (W.presheaf.stalk (p (IsLocalRing.closedPoint ℂ))) = n)
    (hm : ringKrullDim (Y.presheaf.stalk (i (p (IsLocalRing.closedPoint ℂ)))) = m)
    (g : Fin m → Y.presheaf.stalk (i (p (IsLocalRing.closedPoint ℂ))))
    (hY : letI := f.stalkAlgebra (i (p (IsLocalRing.closedPoint ℂ)))
      ∃ b : Module.Basis (Fin m)
          (Y.presheaf.stalk (i (p (IsLocalRing.closedPoint ℂ))))
          Ω[Y.presheaf.stalk (i (p (IsLocalRing.closedPoint ℂ)))⁄ℂ],
        ∀ j, b j = D ℂ
          (Y.presheaf.stalk (i (p (IsLocalRing.closedPoint ℂ)))) (g j))
    (hI : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) (i (p (IsLocalRing.closedPoint ℂ))) =
      Ideal.span (Set.range fun j : {j : Fin m // n ≤ j.val} => g j.1))
    (hW : (let w := p (IsLocalRing.closedPoint ℂ)
      letI := (i ≫ f).stalkAlgebra w
      ∃ b : Module.Basis (Fin n) (W.presheaf.stalk w)
          Ω[W.presheaf.stalk w⁄ℂ],
        ∀ j, b j = D ℂ (W.presheaf.stalk w)
          ((i.stalkMap w) (g (j.castLE (by
            have hdim := ringKrullDim_le_of_surjective (i.stalkMap w).hom
              (i.stalkMap_surjective w)
            rw [hn, hm] at hdim
            exact_mod_cast hdim)))))) :
    let w := p (IsLocalRing.closedPoint ℂ)
    let hnm : n ≤ m := by
      have hdim := ringKrullDim_le_of_surjective (i.stalkMap w).hom
        (i.stalkMap_surjective w)
      rw [hn, hm] at hdim
      exact_mod_cast hdim
    ∃ (U : Y.affineOpens) (hwU : i w ∈ U.1)
      (F : Fin m → Γ(Y, U.1)),
        (∀ j, Y.presheaf.germ U.1 (i w) hwU (F j) = g j) ∧
        (letI := f.hironaka_sectionsAlgebra U.1
          ∃ b : Module.Basis (Fin m) Γ(Y, U.1) Γ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ), U.1),
            ∀ j, b j = (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).universalDerivation ℂ).d (X := op U.1) (F j)) ∧
        i.ker.ideal U = Ideal.span (Set.range fun j : {j : Fin m // n ≤ j.val} =>
          F j.1) ∧
        IsAffineOpen (i ⁻¹ᵁ U.1) ∧
        (letI := (i ≫ f).hironaka_sectionsAlgebra (i ⁻¹ᵁ U.1)
          ∃ b : Module.Basis (Fin n) Γ(W, i ⁻¹ᵁ U.1)
              Γ((letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩; (W).relativeDifferentials ℂ), i ⁻¹ᵁ U.1),
            ∀ j, b j = (letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩; (W).universalDerivation ℂ).d
              (X := op (i ⁻¹ᵁ U.1))
              (W.presheaf.map (homOfLE (show i ⁻¹ᵁ U.1 ≤ i ⁻¹ᵁ U.1 from
                fun _ hx => hx)).op
                (i.app U.1 (F (j.castLE hnm))))) := by
  classical
  let w := p (IsLocalRing.closedPoint ℂ)
  have hnm : n ≤ m := by
    have hdim := ringKrullDim_le_of_surjective (i.stalkMap w).hom
      (i.stalkMap_surjective w)
    rw [hn, hm] at hdim
    exact_mod_cast hdim
  let : Algebra ℂ (W.presheaf.stalk w) := (i ≫ f).stalkAlgebra w
  have hrep : ∃ (V : Y.Opens) (hw : i w ∈ V)
      (F : Fin m → Y.presheaf.obj (Opposite.op V)),
      ∀ j, Y.presheaf.germ V (i w) hw (F j) = g j :=
    Manifold.exists_sections_of_germs Y.sheaf g
  obtain ⟨V, hwV, F, hF⟩ := hrep
  have hY' : letI := f.stalkAlgebra (i w)
      ∃ b : Module.Basis (Fin m) (Y.presheaf.stalk (i w))
          Ω[Y.presheaf.stalk (i w)⁄ℂ],
        ∀ j, b j = D ℂ (Y.presheaf.stalk (i w))
          (Y.presheaf.germ V (i w) hwV (F j)) := by
    simpa only [← hF] using hY
  have hI' : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) (i w) =
      Ideal.span (Set.range fun j : {j : Fin m // n ≤ j.val} =>
        Y.presheaf.germ V (i w) hwV (F j.1)) := by
    rw [hI]
    apply congrArg Ideal.span
    apply Set.ext
    intro z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, hF j⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, (hF j).symm⟩
  have hWgerm (j : Fin n) :
      (i.stalkMap w) (g (j.castLE hnm)) =
        W.presheaf.germ (i ⁻¹ᵁ V) w hwV (i.app V (F (j.castLE hnm))) := by
    rw [← hF (j.castLE hnm)]
    exact i.germ_stalkMap_apply V w hwV (F (j.castLE hnm))
  have hW' : (let w := p (IsLocalRing.closedPoint ℂ)
      letI := (i ≫ f).stalkAlgebra w
      ∃ b : Module.Basis (Fin n) (W.presheaf.stalk w)
          Ω[W.presheaf.stalk w⁄ℂ],
        ∀ j, b j = D ℂ (W.presheaf.stalk w)
          (W.presheaf.germ (i ⁻¹ᵁ V) w hwV
            (i.app V (F (j.castLE hnm))))) := by
    dsimp only
    convert hW using 2
    constructor
    · intro hb j
      exact (hb j).trans (congrArg (D ℂ (W.presheaf.stalk w)) (hWgerm j)).symm
    · intro hb j
      exact (hb j).trans (congrArg (D ℂ (W.presheaf.stalk w)) (hWgerm j))
  obtain ⟨U, hwU, hUV, hBasis, hIdeal, hAffine, hWBasis⟩ :=
    local_conditions_survive_shrinking Y W f i p hp V hwV n m hn hm F hY' hI' hW'
  let F' : Fin m → Γ(Y, U.1) := fun j =>
    Y.presheaf.map (homOfLE hUV).op (F j)
  refine ⟨U, hwU, F', ?_, hBasis,
    hIdeal, hAffine, ?_⟩
  · intro j
    change Y.presheaf.germ U.1 (i w) hwU (F' j) = g j
    dsimp only [F']
    rw [Y.presheaf.germ_res_apply (homOfLE hUV) (i w) hwU (F j)]
    exact hF j
  · have hnat (s : Γ(Y, V)) :
        i.app U (Y.presheaf.map (homOfLE hUV).op s) =
          W.presheaf.map (homOfLE (show i ⁻¹ᵁ U.1 ≤ i ⁻¹ᵁ V from
            fun _ hx => hUV hx)).op (i.app V s) := by
      exact congrArg (fun φ => φ s) (i.naturality (homOfLE hUV).op)
    rcases hWBasis with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro j
    have hd := congrArg
      (fun s : Γ(W, i ⁻¹ᵁ U.1) =>
        (letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩; (W).universalDerivation ℂ).d (X := op (i ⁻¹ᵁ U.1)) s)
      (hnat (F (j.castLE hnm)))
    dsimp only [F']
    simpa using (hb j).trans hd.symm
