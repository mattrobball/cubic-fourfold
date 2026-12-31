module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.Analysis.Complex.Basic
public import Hironaka.Scheme.Smooth.Adapted
public import Hironaka.Scheme.IdealSheaf.StalkIdeal
public import Hironaka.Scheme.Smooth.EtaleCoordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood.specified_frame_localization_spread
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood.prescribed_frame_affine_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood.localized_frame_basis_on_basic_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.closed_immersion_affine_neighborhood

/-!
# The same local differential frames and ideal generators on one affine open

All differentials below are Mathlib's actual relative Kähler differentials.
On affine opens these are the section modules of the differential sheaf;
on local rings they are its stalks. No tangent-space fiber is substituted.
The scheme algebra structures, ideal sheaf and its stalk are the existing
Hironaka/Mathlib constructions. The last clause restricts the original
sections first to the closed subscheme and then to the common open.

The first `n` sections are indexed by `Fin n` and included in `Fin m` using
`n ≤ m`, proved from the surjective closed-immersion stalk map and the given
local dimensions. `{j : Fin m // n ≤ j.val}` indexes the remaining sections.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace KaehlerDifferential

/-- A prescribed finite differential basis at a stalk of a finite-type complex
scheme remains the prescribed basis on every affine subopen of a sufficiently
small neighborhood. This is the specified-section form of Stacks 0B8J. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood"]
theorem specified_differential_frame_neighborhood
    (X : Scheme) (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
    (x : X) (V : X.Opens) (hxV : x ∈ V)
    {ι : Type} [Finite ι] (F : ι → Γ(X, V))
    (hF : letI := f.stalkAlgebra x
      ∃ b : Module.Basis ι (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℂ],
        ∀ j, b j = D ℂ (X.presheaf.stalk x) (X.presheaf.germ V x hxV (F j))) :
    ∃ O : X.Opens, x ∈ O ∧ ∃ hOV : O ≤ V,
      ∀ (U : X.affineOpens) (hUO : U.1 ≤ O),
        letI := f.hironaka_sectionsAlgebra U.1
        (∃ b : Module.Basis ι Γ(X, U.1) Ω[Γ(X, U.1)⁄ℂ],
          ∀ j, b j = D ℂ Γ(X, U.1)
            (X.presheaf.map (homOfLE (hUO.trans hOV)).op (F j))) ∧
        (∃ b : Module.Basis ι Γ(X, U.1)
            Γ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ), U.1),
          ∀ j, b j = (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := Opposite.op U.1)
            (X.presheaf.map (homOfLE (hUO.trans hOV)).op (F j))) := by
  classical
  obtain ⟨A, hA, hxA, hAV⟩ := exists_isAffineOpen_mem_and_subset hxV
  let Aa : X.affineOpens := ⟨A, hA⟩
  let FA : ι → Γ(X, A) := fun j => X.presheaf.map (homOfLE hAV).op (F j)
  obtain ⟨s, hs, hLoc⟩ :=
    specified_frame_localization_spread X f x V hxV Aa hxA hAV F hF
  have hPbasis :
      (letI := f.hironaka_sectionsAlgebra (X.basicOpen s)
        ∃ b : Module.Basis ι Γ(X, X.basicOpen s)
            Ω[Γ(X, X.basicOpen s)⁄ℂ],
          ∀ j, b j = D ℂ Γ(X, X.basicOpen s)
            (X.presheaf.map (homOfLE (X.basicOpen_le s)).op (FA j))) := by
    exact localized_frame_basis_on_basic_open X f Aa s FA hLoc
  have hPrescribed := prescribed_frame_affine_restriction X f A hA s FA
  rcases hPrescribed hPbasis with ⟨_, hAll⟩
  have hxP : x ∈ X.basicOpen s :=
    (mem_basicOpen_iff_notMem_primeIdealOf hA hxA s).mpr hs
  have hPV : X.basicOpen s ≤ V := (X.basicOpen_le s).trans hAV
  refine ⟨X.basicOpen s, hxP, hPV, ?_⟩
  intro U hUP
  letI := f.hironaka_sectionsAlgebra U.1
  obtain ⟨b, c, hb, hc, _⟩ := hAll U hUP
  refine ⟨⟨b, ?_⟩, ⟨c, ?_⟩⟩
  · intro j
    have hmap :
        X.presheaf.map (homOfLE (hUP.trans (X.basicOpen_le s))).op (FA j) =
          X.presheaf.map (homOfLE (hUP.trans hPV)).op (F j) := by
      dsimp [FA]
      have hrestr :
          X.presheaf.map (homOfLE hAV).op ≫
              X.presheaf.map (homOfLE (hUP.trans (X.basicOpen_le s))).op =
            X.presheaf.map (homOfLE (hUP.trans hPV)).op := by
        calc
          _ = X.presheaf.map
              ((homOfLE hAV).op ≫ (homOfLE (hUP.trans (X.basicOpen_le s))).op) := by
            exact (X.presheaf.map_comp _ _).symm
          _ = _ := by
            congr 1
      exact ConcreteCategory.congr_hom hrestr (F j)
    calc
      b j = D ℂ Γ(X, U.1)
          (X.presheaf.map (homOfLE (hUP.trans (X.basicOpen_le s))).op (FA j)) := hb j
      _ = D ℂ Γ(X, U.1)
          (X.presheaf.map (homOfLE (hUP.trans hPV)).op (F j)) := by rw [hmap]
  · intro j
    have hmap :
        X.presheaf.map (homOfLE (hUP.trans (X.basicOpen_le s))).op (FA j) =
          X.presheaf.map (homOfLE (hUP.trans hPV)).op (F j) := by
      dsimp [FA]
      have hrestr :
          X.presheaf.map (homOfLE hAV).op ≫
              X.presheaf.map (homOfLE (hUP.trans (X.basicOpen_le s))).op =
            X.presheaf.map (homOfLE (hUP.trans hPV)).op := by
        calc
          _ = X.presheaf.map
              ((homOfLE hAV).op ≫ (homOfLE (hUP.trans (X.basicOpen_le s))).op) := by
            exact (X.presheaf.map_comp _ _).symm
          _ = _ := by
            congr 1
      exact ConcreteCategory.congr_hom hrestr (F j)
    simpa only [hmap] using hc j

/-- Equality of a coherent ideal stalk with the ideal generated by prescribed
function germs extends to a neighborhood, with the same restricted functions
on every affine subopen. Empty generating families are included. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_ideal_generators_neighborhood"]
theorem specified_ideal_generators_neighborhood
    (X : Scheme) (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
    (I : X.IdealSheafData) (x : X) (V : X.Opens) (hxV : x ∈ V)
    {ι : Type} [Finite ι] (F : ι → Γ(X, V))
    (hF : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal I) x =
      Ideal.span (Set.range fun j => X.presheaf.germ V x hxV (F j))) :
    ∃ O : X.Opens, x ∈ O ∧ ∃ hOV : O ≤ V,
      ∀ (U : X.affineOpens) (hUO : U.1 ≤ O),
        I.ideal U = Ideal.span (Set.range fun j =>
          X.presheaf.map (homOfLE (hUO.trans hOV)).op (F j)) := by
  classical
  obtain ⟨A, hA, hxA, hAVset⟩ := exists_isAffineOpen_mem_and_subset hxV
  have hAV : A ≤ V := hAVset
  let Aa : X.affineOpens := ⟨A, hA⟩
  let v : ι → Γ(X, A) := fun j => X.presheaf.map (homOfLE hAV).op (F j)
  let := X.presheaf.algebra_section_stalk ⟨x, hxA⟩
  have := hA.isLocalization_stalk ⟨x, hxA⟩
  let q := (hA.primeIdealOf ⟨x, hxA⟩).asIdeal
  let Q : Ideal Γ(X, A) := Ideal.span (Set.range v)
  have hmap : (I.ideal Aa).map (algebraMap Γ(X, A) (X.presheaf.stalk x)) =
      Q.map (algebraMap Γ(X, A) (X.presheaf.stalk x)) := by
    change (I.ideal Aa).map (X.presheaf.germ A x hxA).hom = _
    dsimp only [Q]
    rw [← Scheme.IdealSheafData.stalkIdeal_eq_map_germ I Aa hxA, hF,
      Ideal.map_span, ← Set.range_comp]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext j
    exact (X.presheaf.germ_res_apply (homOfLE hAV) x hxA (F j)).symm
  have hnoeth : IsNoetherianRing Γ(X, A) := by
    let := f.hironaka_sectionsAlgebra A
    have := f.finiteType_sectionsAlgebra hA
    exact Algebra.FiniteType.isNoetherianRing ℂ Γ(X, A)
  have hIfg : (I.ideal Aa).FG := IsNoetherian.noetherian _
  have hQfg : Q.FG := Submodule.fg_span (Set.finite_range v)
  obtain ⟨s, hs, heq⟩ := exists_mem_map_eq_map_of_localization q.primeCompl
    (I.ideal Aa) Q hIfg hQfg hmap
  let O := X.basicOpen s
  have hO : IsAffineOpen O := hA.basicOpen s
  have hOA : O ≤ A := X.basicOpen_le s
  have hxO : x ∈ O := (mem_basicOpen_iff_notMem_primeIdealOf hA hxA s).mpr hs
  let := restrictAlgebra (X := X) hOA
  have : IsLocalization.Away s Γ(X, O) :=
    hA.isLocalization_of_eq_basicOpen s (homOfLE hOA) rfl
  have hgen : I.ideal ⟨O, hO⟩ = Ideal.span (Set.range fun j =>
      X.presheaf.map (homOfLE hOA).op (v j)) := by
    rw [← I.map_ideal (U := ⟨O, hO⟩) (V := Aa) hOA]
    change (I.ideal Aa).map (algebraMap Γ(X, A) Γ(X, O)) = _
    rw [heq Γ(X, O)]
    dsimp only [Q]
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  refine ⟨O, hxO, hOA.trans hAV, fun U hUO => ?_⟩
  rw [← I.map_ideal (U := U) (V := ⟨O, hO⟩) hUO, hgen,
    Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext j
  change X.presheaf.map (homOfLE hUO).op
    (X.presheaf.map (homOfLE hOA).op
      (X.presheaf.map (homOfLE hAV).op (F j))) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp,
    ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- A shared affine shrinking preserves the specified differential frames and
ideal generators on one affine neighborhood. Differential bases at the point
and on the neighborhood are bases of the actual relative Kähler differential
sheaves, and each basis vector is the sheaf derivation of the same chosen
function or its actual restriction. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking"]
theorem local_conditions_survive_shrinking
    (Y W : Scheme) (f : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f] [QuasiCompact f]
    (i : W ⟶ Y) [IsClosedImmersion i]
    (p : Spec (.of ℂ) ⟶ W) (_hp : p ≫ i ≫ f = 𝟙 _)
    (V : Y.Opens) (hwV : i (p (IsLocalRing.closedPoint ℂ)) ∈ V)
    (n m : ℕ)
    (hn : ringKrullDim (W.presheaf.stalk (p (IsLocalRing.closedPoint ℂ))) = n)
    (hm : ringKrullDim (Y.presheaf.stalk (i (p (IsLocalRing.closedPoint ℂ)))) = m)
    (F : Fin m → Γ(Y, V)) :
    let w := p (IsLocalRing.closedPoint ℂ)
    let hnm : n ≤ m := by
      have hdim := ringKrullDim_le_of_surjective (i.stalkMap w).hom
        (i.stalkMap_surjective w)
      rw [hn, hm] at hdim
      exact_mod_cast hdim
    letI := f.stalkAlgebra (i w)
    letI := (i ≫ f).stalkAlgebra w
    (∃ b : Module.Basis (Fin m) (Y.presheaf.stalk (i w))
        Ω[Y.presheaf.stalk (i w)⁄ℂ],
      ∀ j, b j = D ℂ (Y.presheaf.stalk (i w))
        (Y.presheaf.germ V (i w) hwV (F j))) →
    (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal i.ker) (i w) =
      Ideal.span (Set.range fun j : {j : Fin m // n ≤ j.val} =>
        Y.presheaf.germ V (i w) hwV (F j.1)) →
    (∃ b : Module.Basis (Fin n) (W.presheaf.stalk w)
        Ω[W.presheaf.stalk w⁄ℂ],
      ∀ j, b j = D ℂ (W.presheaf.stalk w)
        (W.presheaf.germ (i ⁻¹ᵁ V) w hwV
          (i.app V (F (j.castLE hnm))))) →
    ∃ (U : Y.affineOpens), i w ∈ U.1 ∧ ∃ hUV : U.1 ≤ V,
      (∃ b : Module.Basis (Fin m) Γ(Y, U.1)
          Γ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ), U.1),
        ∀ j, b j = (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).universalDerivation ℂ).d (X := Opposite.op U.1)
          (Y.presheaf.map (homOfLE hUV).op (F j))) ∧
      i.ker.ideal U = Ideal.span (Set.range fun j : {j : Fin m // n ≤ j.val} =>
        Y.presheaf.map (homOfLE hUV).op (F j.1)) ∧
      IsAffineOpen (i ⁻¹ᵁ U.1) ∧
      (∃ b : Module.Basis (Fin n) Γ(W, i ⁻¹ᵁ U.1)
          Γ((letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩; (W).relativeDifferentials ℂ), i ⁻¹ᵁ U.1),
        ∀ j, b j = (letI : (W).Over (Spec (CommRingCat.of ℂ)) := ⟨(i ≫ f)⟩; (W).universalDerivation ℂ).d
          (X := Opposite.op (i ⁻¹ᵁ U.1))
          (W.presheaf.map (homOfLE (show i ⁻¹ᵁ U.1 ≤ i ⁻¹ᵁ V from
            fun _ hx => hUV hx)).op (i.app V (F (j.castLE hnm))))) := by
  classical
  dsimp only
  intro hY hI hW
  let w := p (IsLocalRing.closedPoint ℂ)
  have hnm : n ≤ m := by
    have hdim := ringKrullDim_le_of_surjective (i.stalkMap w).hom
      (i.stalkMap_surjective w)
    rw [hn, hm] at hdim
    exact_mod_cast hdim
  letI := f.stalkAlgebra (i w)
  letI := (i ≫ f).stalkAlgebra w
  obtain ⟨OY, hxOY, hOYV, hYlocal⟩ :=
    specified_differential_frame_neighborhood Y f (i w) V hwV F hY
  obtain ⟨OI, hxOI, hOIV, hIlocal⟩ :=
    specified_ideal_generators_neighborhood Y f i.ker (i w) V hwV
      (fun j : {j : Fin m // n ≤ j.val} => F j.1) hI
  let FW : Fin n → Γ(W, i ⁻¹ᵁ V) :=
    fun j => i.app V (F (j.castLE hnm))
  have hFW : (letI := (i ≫ f).stalkAlgebra w
      ∃ b : Module.Basis (Fin n) (W.presheaf.stalk w)
          Ω[W.presheaf.stalk w⁄ℂ],
        ∀ j, b j = D ℂ (W.presheaf.stalk w)
          (W.presheaf.germ (i ⁻¹ᵁ V) w hwV (FW j))) := by
    simpa [FW] using hW
  obtain ⟨OW, hwOW, hOWV, hWlocal⟩ :=
    specified_differential_frame_neighborhood W (i ≫ f) w (i ⁻¹ᵁ V)
      (by simpa using hwV) FW hFW
  let N : Y.Opens := OY ⊓ OI ⊓ V
  have hN : i w ∈ N := by
    exact ⟨⟨hxOY, hxOI⟩, hwV⟩
  obtain ⟨U, hxU, hUN, hUOW⟩ :=
    closed_immersion_affine_neighborhood Y W i
      (Topology.IsClosedEmbedding.isInducing (IsClosedImmersion.isClosedEmbedding i))
      w OW hwOW N hN
  have hNOY : N ≤ OY := by
    dsimp [N]
    exact inf_le_left.trans inf_le_left
  have hNOI : N ≤ OI := by
    dsimp [N]
    exact inf_le_left.trans inf_le_right
  have hNV : N ≤ V := by
    dsimp [N]
    exact inf_le_right
  have hUOY : U.1 ≤ OY := hUN.trans hNOY
  have hUOI : U.1 ≤ OI := hUN.trans hNOI
  have hUV : U.1 ≤ V := hUOI.trans hOIV
  have hYatU := hYlocal U hUOY
  have hIatU := hIlocal U hUOI
  have hIgen : i.ker.ideal U =
      Ideal.span (Set.range fun j : {j : Fin m // n ≤ j.val} =>
        Y.presheaf.map (homOfLE hUV).op (F j.1)) := by
    calc
      i.ker.ideal U = Ideal.span (Set.range fun j : {j : Fin m // n ≤ j.val} =>
          Y.presheaf.map (homOfLE (hUOI.trans hOIV)).op (F j.1)) := hIatU
      _ = Ideal.span (Set.range fun j : {j : Fin m // n ≤ j.val} =>
          Y.presheaf.map (homOfLE hUV).op (F j.1)) := by
        apply congrArg Ideal.span
        apply congrArg Set.range
        funext j
        congr 1
  have hAffPre : IsAffineOpen (i ⁻¹ᵁ U.1) := by
    letI : IsAffineHom i := inferInstance
    exact IsAffineHom.isAffine_preimage U.1 U.property
  let UW : W.affineOpens := ⟨i ⁻¹ᵁ U.1, hAffPre⟩
  have hWatU := hWlocal UW hUOW
  rcases hYatU.2 with ⟨bY, hbY⟩
  rcases hWatU.2 with ⟨bW, hbW⟩
  refine ⟨U, hxU, hUV, ?_⟩
  refine ⟨⟨bY, ?_⟩, hIgen, hAffPre, ⟨bW, ?_⟩⟩
  · intro j
    simpa using hbY j
  · intro j
    simpa [FW] using hbW j
