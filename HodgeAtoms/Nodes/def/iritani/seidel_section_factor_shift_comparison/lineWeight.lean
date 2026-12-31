module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Hom
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctors.FlatPullbackStalk

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A section of the ambient projection, meeting the closed immersion
over a point, detects the nonzero conormal map at that point. -/
theorem conormalSquareMap_ne_zero_of_section {X Y B P : Scheme.{0}}
    {i : X ⟶ Y} {z : B ⟶ P} [IsClosedImmersion i] [IsClosedImmersion z]
    {m : X ⟶ B} {p : Y ⟶ P} (c : i ≫ p = m ≫ z)
    (f : P ⟶ Y) (x : B ⟶ X) (hx : x ≫ m = 𝟙 B)
    (hf : f ≫ p = 𝟙 P) (h : z ≫ f = x ≫ i)
    (v : 𝟙_ B.Modules ≅ z.conormal.obj) [Nontrivial Γ(B, ⊤)] :
    Stack.conormalSquareMap c ≠ (0 : (Scheme.Modules.pullback m).obj z.conormal.obj ⟶ i.conormal.obj) := by
  have cc : z ≫ (f ≫ p) = (x ≫ m) ≫ z := by rw [hx, hf, Category.id_comp, Category.comp_id]
  have : IsIso (x ≫ m) := by rw [hx]; infer_instance
  have : IsIso (f ≫ p) := by rw [hf]; infer_instance
  have sq : IsPullback z (x ≫ m) (f ≫ p) z := IsPullback.of_vert_isIso ⟨cc⟩
  have : IsIso (Stack.conormalSquareMap cc) := conormalSquareFlatIso sq
  let k : (Scheme.Modules.pullback x).obj ((Scheme.Modules.pullback m).obj z.conormal.obj) ⟶
      z.conormal.obj := (Scheme.Modules.pullbackComp x m).hom.app z.conormal.obj ≫ Stack.conormalSquareMap cc
  have : IsIso k := by
    exact (inferInstance : IsIso (((Scheme.Modules.pullbackComp x m).app z.conormal.obj).hom ≫ (asIso (Stack.conormalSquareMap cc)).hom))
  intro he
  have hk : k = 0 := by
    dsimp only [k]
    erw [← conormalSquareMap_pasting c h cc, he, Functor.map_zero, zero_comp]
  have hid : 𝟙 z.conormal.obj = 0 := by
    exact (IsIso.inv_hom_id k).symm.trans
      ((congrArg (fun t => inv k ≫ t) hk).trans (comp_zero))
  have hu : 𝟙 (𝟙_ B.Modules) = 0 := by
    have hh : v.hom ≫ 𝟙 _ ≫ v.inv = 0 := by erw [hid, zero_comp, comp_zero]
    simpa only [Category.id_comp, Iso.hom_inv_id] using hh
  have hz : globalSectionsSmul (𝟙_ B.Modules) (1 : Γ(B, ⊤)) =
      globalSectionsSmul _ (0 : Γ(B, ⊤)) := by
    rw [globalSectionsSmul_one, globalSectionsSmul_zero, hu]
  exact one_ne_zero (globalSectionsSmul_injective _ hz)

/-- An endomorphism of a line bundle is determined on any line
subsheaf, since it is multiplication by a global function. -/
theorem lineEndomorphism_ext_of_mono {X : Scheme.{0}} {L M : X.Modules}
    [SheafOfModules.isInvertible X L] [SheafOfModules.isInvertible X M]
    (i : L ⟶ M) [Mono i] {a b : M ⟶ M} (h : i ≫ a = i ≫ b) : a = b := by
  obtain ⟨r, hr, _⟩ := existsUnique_globalSectionsSmul_eq M a
  obtain ⟨s, hs, _⟩ := existsUnique_globalSectionsSmul_eq M b
  rw [← hr, ← hs, ← globalSectionsSmul_naturality, ← globalSectionsSmul_naturality] at h
  have he : r = s := globalSectionsSmul_injective L ((cancel_mono i).mp h)
  rw [← hr, ← hs, he]

/-- Flat pullback of a nonzero map between lines on an integral scheme
is still a monomorphism. -/
theorem flatPullbackMono_of_nonzero_lineMap {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (q : Y ⟶ X) [Flat q] {L M : X.Modules}
    [hL : SheafOfModules.isInvertible X L] [hM : SheafOfModules.isInvertible X M]
    (i : L ⟶ M) (hi : i ≠ 0) : Mono ((Scheme.Modules.pullback q).map i) := by
  let A : InvertibleSheaf X := ⟨L, hL⟩
  let B : InvertibleSheaf X := ⟨M, hM⟩
  apply Stacks.AlgebraicGeometry.Scheme.Modules.mono_pullback_map_of_flat q i
  apply (InvertibleSheaf.mono_twistedToUnit_iff A B i).mp
  exact InvertibleSheaf.mono_of_ne_zero_to_unit
    (InvertibleSheaf.tensorProduct A (InvertibleSheaf.dual B)) _
    (fun he => hi ((InvertibleSheaf.twistedToUnit_eq_zero_iff A B i).mp he))

end HodgeAtoms
