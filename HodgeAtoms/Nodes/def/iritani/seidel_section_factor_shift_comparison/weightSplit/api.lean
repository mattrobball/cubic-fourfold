module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.weightSplit
import all HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.weightSplit
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization.api
import StacksFrontier.AlgebraicGeometry.Topologies.ZariskiQuasicoherentSheaf
import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- A scalar linearization on a fixed base has just the specified character,
and its summand there is the original sheaf. -/
theorem characterWeightSummand_of_scalar
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    (E : X.Modules) (b : ℤ) :
    letI : ModObj (G[R]) (Over.mk p) := ModObj.trivialAction _ _
    let q := (snd (G[R]) (Over.mk p)).left
    let w := (fst (G[R]) (Over.mk p)).left.appTop
      ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv
          (MonoidAlgebra.single (χ b) (1 : R)))
    ∀ (L : CoherentLinearizationGeneral (G := G[R]) p E)
      (D : CharacterWeightDecomposition p E L rfl),
      L.pullbackIso.hom = globalSectionsSmul ((Scheme.Modules.pullback q).obj E) w →
      (∀ c : ℤ, c ≠ b → IsZero (D.summand c).toSheafOfModules) ∧
      Nonempty ((D.summand b).toSheafOfModules ≅ E) := by
  let : ModObj (G[R]) (Over.mk p) := ModObj.trivialAction _ _
  intro q w L D h
  have hs := characterWeightSummand_of_split p E L rfl D {b} (fun _ => E)
    (fun _ => 𝟙 E) (fun _ => 𝟙 E) (by simp)
    (by simp) (by simp) (by
      intro c hc U _ t
      obtain rfl := Finset.mem_singleton.mp hc
      dsimp only
      erw [h, Stacks.Sites.pullbackCongr_refl q]
      have mul_apply {Y : Scheme} (M : Y.Modules) (r : Γ(Y, ⊤)) (O : Y.Opens) (x : Γ(M, O)) :
          (globalSectionsSmul M r).app O x = Y.presheaf.map O.leTop.op r • x := by
        rw [globalSectionsSmul_app]
        rfl
      exact mul_apply ((Scheme.Modules.pullback q).obj E) w (q ⁻¹ᵁ U)
        (q.pullbackSections E U (Scheme.Modules.Hom.app (𝟙 E) U t)))
  exact ⟨fun c hc => hs.1 c (by simpa using hc), hs.2 b (by simp)⟩

/-- Conjugating a scalar by an isomorphism preserves the scalar. -/
theorem globalSectionsSmul_conjugate {X : Scheme} {M N : X.Modules}
    (e : M ≅ N) (w : Γ(X, ⊤)) :
    e.hom ≫ globalSectionsSmul N w ≫ e.inv = globalSectionsSmul M w := by
  rw [globalSectionsSmul_naturality, Iso.hom_inv_id_assoc]

/-- On a fixed base the inverse transpose of a scalar conormal comparison
acts by the reciprocal scalar on the normal bundle. -/
theorem normalScalar_of_conormalInverse {X Y : Scheme} (q : Y ⟶ X)
    (C : FiniteLocallyFreeSheaf X)
    (e : (Scheme.Modules.pullback q).obj C.obj ≅ (Scheme.Modules.pullback q).obj C.obj)
    (w : Γ(Y, ⊤)) (he : e.inv = globalSectionsSmul _ w) :
    let F := FiniteLocallyFreeSheaf.pullback q
    let d := FiniteLocallyFreeSheaf.pullbackDualIso q C
    let i : F.obj C ≅ F.obj C := ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C) ≪≫ e ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C).symm)
    let j := d ≪≫ FiniteLocallyFreeSheaf.dualFunctor.mapIso i.symm.op ≪≫ d.symm
    let u := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C.dual)
    (u.symm ≪≫ (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso j ≪≫ u).hom =
      globalSectionsSmul _ w := by
  intro F d i j u
  have hi : i.inv.hom = globalSectionsSmul (F.obj C).obj w := by
    let a := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q C)
    change a.hom ≫ e.inv ≫ a.inv = _
    rw [he]
    exact globalSectionsSmul_conjugate a w
  have hd : (FiniteLocallyFreeSheaf.dualFunctor.map i.inv.op).hom =
      globalSectionsSmul (F.obj C).dual.obj w := by
    rw [FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    change (MonoidalClosed.pre i.inv.hom).app (𝟙_ Y.Modules) = _
    rw [hi, pre_globalSectionsSmul, ihom_map_globalSectionsSmul]
  have hj : j.hom.hom = globalSectionsSmul (F.obj C.dual).obj w := by
    change d.hom.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map i.inv.op).hom ≫ d.inv.hom = _
    rw [hd]
    exact globalSectionsSmul_conjugate ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso d) w
  change u.inv ≫ j.hom.hom ≫ u.hom = _
  rw [hj]
  exact globalSectionsSmul_conjugate u.symm w

/-- The character on a fixed immersion's normal bundle can be read directly
from the inverse comparison on the conormal sheaf. -/
theorem equivariantNormalLinearization_scalar {S : Scheme} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Scheme} {pZ : Z ⟶ S} {pW : W ⟶ S} [IsLocallyNoetherian Z]
    [ModObj G (Over.mk pW)] (i : Over.mk pZ ⟶ Over.mk pW)
    [IsClosedImmersion i.left] (hC : Scheme.Modules.isFiniteLocallyFree Z i.left.conormal.obj) :
    letI : ModObj G (Over.mk pZ) := ModObj.trivialAction _ _
    ∀ [IsModHom G i] (w : Γ((G ⊗ Over.mk pZ).left, ⊤)),
    (equivariantConormalPullbackIso (G := G) i).inv = globalSectionsSmul _ w →
    (equivariantNormalLinearization (G := G) i hC).pullbackIso.hom =
      globalSectionsSmul _ w := by
  let : ModObj G (Over.mk pZ) := ModObj.trivialAction _ _
  intro hi w he
  rw [equivariantNormalLinearization_pullbackIso, equivariantNormalPullbackIso_eq]
  exact normalScalar_of_conormalInverse (snd G (Over.mk pZ)).left
    ⟨i.left.conormal.obj, hC⟩ (equivariantConormalPullbackIso (G := G) i) w he

end HodgeAtoms
