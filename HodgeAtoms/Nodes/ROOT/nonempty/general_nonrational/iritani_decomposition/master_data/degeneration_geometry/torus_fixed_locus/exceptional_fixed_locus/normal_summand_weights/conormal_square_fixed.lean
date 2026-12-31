module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The conormal map of a square `i' ≫ q = h ≫ i` of closed immersions is unchanged when it is
followed by the conormal endomorphism of `i'` induced by an ambient endomorphism `τ` that fixes
`i'` (`i' ≫ τ = i'`) and lies over `q` (`τ ≫ q = q`). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_fixed"]
theorem conormalSquareMap_comp_fixed {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i) {τ : P' ⟶ P'} (hτ : i' ≫ τ = i') (hτq : τ ≫ q = q) :
    HodgeAtoms.Stack.conormalSquareMap comm ≫
        (Scheme.Modules.pullbackId U').inv.app i'.conormal.obj ≫
          HodgeAtoms.Stack.conormalSquareMap (i := i') (i' := i') (h := 𝟙 U') (q := τ)
            (show i' ≫ τ = 𝟙 U' ≫ i' by rw [hτ, Category.id_comp]) =
      HodgeAtoms.Stack.conormalSquareMap comm := by
  have commτ : i' ≫ τ = 𝟙 U' ≫ i' := by rw [hτ, Category.id_comp]
  let CC : U'.Modules := i'.conormal.obj
  let B : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ CC :=
    HodgeAtoms.Stack.conormalSquareMap comm
  let G₁ : CC ⟶ (Scheme.Modules.pullback (𝟙 U')).obj CC :=
    (Scheme.Modules.pullbackId U').inv.app CC
  let G₂ : (Scheme.Modules.pullback (𝟙 U')).obj CC ⟶ CC :=
    HodgeAtoms.Stack.conormalSquareMap commτ
  show B ≫ G₁ ≫ G₂ = B
  -- Maps out of `h^* (I/I²)` are tested on the pullbacks along `h ≫ i` of sections of `I`.
  let AE : (Scheme.Modules.pullback (h ≫ i)).obj i.ker.sheaf ≅
      (Scheme.Modules.pullback h).obj i.conormal.obj :=
    ((Scheme.Modules.pullbackComp h i).app i.ker.sheaf).symm ≪≫
      (Scheme.Modules.pullback h).mapIso i.conormalObjIsoPullbackKer.symm
  refine (cancel_epi AE.hom).1 ?_
  show ((Scheme.Modules.pullbackComp h i).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv) ≫ (B ≫ G₁ ≫ G₂) =
    ((Scheme.Modules.pullbackComp h i).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv) ≫ B
  rw [Category.assoc, Category.assoc]
  apply Scheme.Modules.pullback_hom_ext
  intro V g
  refine (Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections h i
    i.conormalObjIsoPullbackKer.inv (B ≫ G₁ ≫ G₂) V g).trans
      (Eq.trans ?_ (Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections h i
        i.conormalObjIsoPullbackKer.inv B V g).symm)
  obtain ⟨Φ, hΦ, -⟩ := HodgeAtoms.Stack.conormalSquareMap_spec comm
  let f : Γ(P, V) := (i.ker.sheafι.val.app (Opposite.op V)).hom g
  -- The `q`-pullback of `g`, as a section of the ideal sheaf of `i'`.
  let g' : Γ(i'.ker.sheaf, q ⁻¹ᵁ V) := Φ.app (q ⁻¹ᵁ V) (q.pullbackSections i.ker.sheaf V g)
  have hg'2 : Scheme.Modules.Hom.app i'.ker.sheafι (q ⁻¹ᵁ V) g' =
      (q.appLE V (q ⁻¹ᵁ V) le_rfl).hom f := by
    have key : Scheme.Modules.Hom.app i'.ker.sheafι (q ⁻¹ᵁ V) g' =
        (Scheme.Modules.pullbackObjUnitIso q).hom.app (q ⁻¹ᵁ V)
          (((Scheme.Modules.pullback q).map i.ker.sheafι).app (q ⁻¹ᵁ V)
            (q.pullbackSections i.ker.sheaf V g)) :=
      congrArg (fun ψ => Scheme.Modules.Hom.app ψ (q ⁻¹ᵁ V)
        (q.pullbackSections i.ker.sheaf V g)) hΦ
    refine key.trans ?_
    erw [Scheme.Hom.pullbackSections_naturality]
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε q V
      (Scheme.Modules.Hom.app i.ker.sheafι V g)
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    rw [Scheme.Hom.appLE_eq_app]
    exact hε
  have hg' : (i'.ker.sheafι.val.app (Opposite.op (q ⁻¹ᵁ V))).hom g' =
      (q.appLE V (q ⁻¹ᵁ V) le_rfl).hom f := hg'2
  have hO' : h ⁻¹ᵁ (i ⁻¹ᵁ V) ≤ i' ⁻¹ᵁ (q ⁻¹ᵁ V) := by
    change (h ≫ i) ⁻¹ᵁ V ≤ (i' ≫ q) ⁻¹ᵁ V
    rw [comm]
  -- The value of the comparison on the pulled-back section.
  -- The value of the square map.
  let y : Γ(i'.conormal.obj, h ⁻¹ᵁ (i ⁻¹ᵁ V)) :=
    Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (h ⁻¹ᵁ (i ⁻¹ᵁ V))
      (i'.pullbackSectionsLE i'.ker.sheaf (q ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) hO' g')
  have hΨ : (HodgeAtoms.Stack.conormalSquareMap comm).app (h ⁻¹ᵁ (i ⁻¹ᵁ V))
      (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
          (i.pullbackSections i.ker.sheaf V g))) = y :=
    conormalSquareMap_app_pullbackSectionsLE comm V (q ⁻¹ᵁ V) le_rfl g g' hg'
      (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl hO'
  -- The conormal endomorphism of `τ` fixes `y`.
  let y₀ : Γ(CC, i' ⁻¹ᵁ (q ⁻¹ᵁ V)) :=
    Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (i' ⁻¹ᵁ (q ⁻¹ᵁ V))
      (i'.pullbackSections i'.ker.sheaf (q ⁻¹ᵁ V) g')
  have hy : y = CC.presheaf.map (homOfLE hO').op y₀ := by
    simp only [y]
    erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Modules.Hom.naturality_apply]
  have hId : ((Scheme.Modules.pullbackId U').inv.app CC).app (h ⁻¹ᵁ (i ⁻¹ᵁ V)) y =
      Scheme.Hom.pullbackSectionsLE (𝟙 U') CC (i' ⁻¹ᵁ (q ⁻¹ᵁ V)) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) hO' y₀ := by
    rw [hy]
    erw [Scheme.Modules.Hom.naturality_apply]
    have h1 := Scheme.Hom.pullbackSections_id CC (i' ⁻¹ᵁ (q ⁻¹ᵁ V)) y₀
    have h2 : ((Scheme.Modules.pullbackId U').inv.app CC).app (i' ⁻¹ᵁ (q ⁻¹ᵁ V)) y₀ =
        Scheme.Hom.pullbackSections (𝟙 U') CC (i' ⁻¹ᵁ (q ⁻¹ᵁ V)) y₀ := by
      conv_lhs => rw [← h1]
      exact congrArg (fun ψ => Scheme.Modules.Hom.app ψ (i' ⁻¹ᵁ (q ⁻¹ᵁ V))
          (Scheme.Hom.pullbackSections (𝟙 U') CC (i' ⁻¹ᵁ (q ⁻¹ᵁ V)) y₀))
        ((Scheme.Modules.pullbackId U').hom_inv_id_app CC)
    rw [h2]
    exact (Scheme.Hom.pullbackSectionsLE_apply (𝟙 U') CC _ _ hO' y₀).symm
  have hle2 : τ ⁻¹ᵁ (q ⁻¹ᵁ V) ≤ q ⁻¹ᵁ V := by
    change (τ ≫ q) ⁻¹ᵁ V ≤ q ⁻¹ᵁ V
    rw [hτq]
  let g'' : Γ(i'.ker.sheaf, τ ⁻¹ᵁ (q ⁻¹ᵁ V)) :=
    i'.ker.sheaf.presheaf.map (homOfLE hle2).op g'
  have happLE : ∀ (k : P' ⟶ P) (_ : k = q) (W' : P'.Opens) (e₁ : W' ≤ k ⁻¹ᵁ V)
      (e₂ : W' ≤ q ⁻¹ᵁ V), k.appLE V W' e₁ = q.appLE V W' e₂ := by
    intro k hk W' e₁ e₂
    subst hk
    rfl
  have hg'' : (i'.ker.sheafι.val.app (Opposite.op (τ ⁻¹ᵁ (q ⁻¹ᵁ V)))).hom g'' =
      (τ.appLE (q ⁻¹ᵁ V) (τ ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl).hom
        ((i'.ker.sheafι.val.app (Opposite.op (q ⁻¹ᵁ V))).hom g') := by
    change Scheme.Modules.Hom.app i'.ker.sheafι _ g'' =
      (τ.appLE (q ⁻¹ᵁ V) (τ ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl).hom
        (Scheme.Modules.Hom.app i'.ker.sheafι (q ⁻¹ᵁ V) g')
    simp only [g'']
    rw [Scheme.IdealSheafData.sheafι_app_map, hg'2]
    change (q.appLE V (q ⁻¹ᵁ V) le_rfl ≫ P'.presheaf.map (homOfLE hle2).op).hom f =
      (q.appLE V (q ⁻¹ᵁ V) le_rfl ≫ τ.appLE (q ⁻¹ᵁ V) (τ ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl).hom f
    rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE,
      happLE (τ ≫ q) hτq (τ ⁻¹ᵁ (q ⁻¹ᵁ V)) _ hle2]
  have hO₂ : h ⁻¹ᵁ (i ⁻¹ᵁ V) ≤ i' ⁻¹ᵁ (τ ⁻¹ᵁ (q ⁻¹ᵁ V)) := by
    refine hO'.trans (le_of_eq ?_)
    change i' ⁻¹ᵁ (q ⁻¹ᵁ V) = (i' ≫ τ) ⁻¹ᵁ (q ⁻¹ᵁ V)
    rw [hτ]
  have hτstep := conormalSquareMap_app_pullbackSectionsLE commτ (q ⁻¹ᵁ V)
    (τ ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl g' g'' hg'' (h ⁻¹ᵁ (i ⁻¹ᵁ V)) hO' hO₂
  have hγ : (HodgeAtoms.Stack.conormalSquareMap commτ).app (h ⁻¹ᵁ (i ⁻¹ᵁ V))
      (((Scheme.Modules.pullbackId U').inv.app CC).app (h ⁻¹ᵁ (i ⁻¹ᵁ V)) y) = y := by
    rw [hId]
    refine hτstep.trans ?_
    simp only [y, g'']
    rw [Scheme.Hom.pullbackSectionsLE_map]
  let x : Γ((Scheme.Modules.pullback h).obj i.conormal.obj, h ⁻¹ᵁ (i ⁻¹ᵁ V)) :=
    h.pullbackSections i.conormal.obj (i ⁻¹ᵁ V)
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
        (i.pullbackSections i.ker.sheaf V g))
  have hR : Scheme.Modules.Hom.app B (h ⁻¹ᵁ (i ⁻¹ᵁ V)) x = y :=
    (congrArg (fun z => Scheme.Modules.Hom.app B (h ⁻¹ᵁ (i ⁻¹ᵁ V)) z)
      (Scheme.Hom.pullbackSectionsLE_self h i.conormal.obj (i ⁻¹ᵁ V) _).symm).trans hΨ
  have hγ' : Scheme.Modules.Hom.app G₂ (h ⁻¹ᵁ (i ⁻¹ᵁ V))
      (Scheme.Modules.Hom.app G₁ (h ⁻¹ᵁ (i ⁻¹ᵁ V)) y) = y := hγ
  have final : Scheme.Modules.Hom.app G₂ (h ⁻¹ᵁ (i ⁻¹ᵁ V))
      (Scheme.Modules.Hom.app G₁ (h ⁻¹ᵁ (i ⁻¹ᵁ V))
        (Scheme.Modules.Hom.app B (h ⁻¹ᵁ (i ⁻¹ᵁ V)) x)) =
      Scheme.Modules.Hom.app B (h ⁻¹ᵁ (i ⁻¹ᵁ V)) x := by
    rw [hR]
    exact hγ'
  have compApp : ∀ {M N K : U'.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (W : U'.Opens)
      (s : Γ(M, W)), Scheme.Modules.Hom.app (φ ≫ ψ) W s =
        Scheme.Modules.Hom.app ψ W (Scheme.Modules.Hom.app φ W s) := fun _ _ _ _ => rfl
  rw [compApp, compApp]
  have hR2 : Scheme.Modules.Hom.app B (h ⁻¹ᵁ (i ⁻¹ᵁ V))
      (h.pullbackSections i.conormal.obj (i ⁻¹ᵁ V)
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
          (i.pullbackSections i.ker.sheaf V g))) = y := hR
  rw [hR2]
  exact hγ'

end HodgeAtoms
