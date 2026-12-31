module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.restricted_section.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Basis

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Scheme.Modules
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- The section inclusions of a chamber in degree `d` are the values on affine opens of a morphism
from the degree-`d` invariant sheaf to the pushforward of the `d`th tensor power of the line
bundle. -/
theorem exists_invariantSections_hom {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p) (r : ℤ) (hr : r ∈ chamber.twists) (d : ℕ) :
    ∃ e : (chamber.invariantGradedAlgebra r hr).obj.X d ⟶
        (Scheme.Modules.pushforward (p.left : X ⟶ Y)).obj
          (TauCeti.tensorPow chamber.lineBundle.obj d),
      ∀ (W : Y.affineOpens) (s : Γ((chamber.invariantGradedAlgebra r hr).obj.X d, W.1)),
        e.app W.1 s = chamber.sectionMap r hr W d
          ⟨DirectSum.of _ d s,
            (chamber.invariantGradedAlgebra r hr).obj.of_mem_gradedSectionsGrading d s⟩ := by
  let A := chamber.invariantGradedAlgebra r hr
  let N := (Scheme.Modules.pushforward (p.left : X ⟶ Y)).obj
    (TauCeti.tensorPow chamber.lineBundle.obj d)
  let g (W : Y.affineOpens) : Γ(A.obj.X d, W.1) →+ Γ(N, W.1) :=
    { toFun := fun s => chamber.sectionMap r hr W d
        ⟨DirectSum.of _ d s, A.obj.of_mem_gradedSectionsGrading d s⟩
      map_zero' := by
        have h : (⟨DirectSum.of _ d (0 : Γ(A.obj.X d, W.1)),
            A.obj.of_mem_gradedSectionsGrading d 0⟩ : A.obj.gradedSectionsGrading W.1 d) = 0 :=
          Subtype.ext (map_zero _)
        rw [h]
        exact map_zero (chamber.sectionMap r hr W d)
      map_add' := fun s t => by
        have h : (⟨DirectSum.of _ d (s + t), A.obj.of_mem_gradedSectionsGrading d (s + t)⟩ :
              A.obj.gradedSectionsGrading W.1 d) =
            ⟨DirectSum.of _ d s, A.obj.of_mem_gradedSectionsGrading d s⟩ +
              ⟨DirectSum.of _ d t, A.obj.of_mem_gradedSectionsGrading d t⟩ :=
          Subtype.ext (map_add (DirectSum.of (fun n => Γ(A.obj.X n, W.1)) d) s t)
        rw [h]
        exact map_add (chamber.sectionMap r hr W d) _ _ }
  obtain ⟨e, he⟩ := Stacks.AlgebraicGeometry.ModuleHomGlue.exists_hom_of_isBasis
    (M := A.obj.X d) (N := N) (fun W : Y.affineOpens => W.1)
    (by simpa using Y.isBasis_affineOpens) g
    (fun W W' h s => by
      have hres : A.obj.restrictGradedSectionsGradedHom (homOfLE h) (DirectSum.of _ d s) =
          DirectSum.of _ d ((A.obj.X d).presheaf.map (homOfLE h).op s) := by
        simp only [← GradedRingHom.coe_toRingHom,
          CategoryTheory.CommMon.restrictGradedSectionsGradedHom_toRingHom]
        exact A.obj.restrictGradedSections_of (homOfLE h) d s
      have hs : (⟨DirectSum.of _ d ((A.obj.X d).presheaf.map (homOfLE h).op s),
            A.obj.of_mem_gradedSectionsGrading d _⟩ : A.obj.gradedSectionsGrading W'.1 d) =
          ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) (DirectSum.of _ d s),
            (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem
              (A.obj.of_mem_gradedSectionsGrading d s)⟩ := Subtype.ext hres.symm
      change chamber.sectionMap r hr W' d _ = _
      rw [hs]
      exact chamber.sectionMap_res r hr h d
        ⟨DirectSum.of _ d s, A.obj.of_mem_gradedSectionsGrading d s⟩)
    (fun W c s => by
      have h : (⟨DirectSum.of _ d (c • s), A.obj.of_mem_gradedSectionsGrading d (c • s)⟩ :
            A.obj.gradedSectionsGrading W.1 d) =
          c • ⟨DirectSum.of _ d s, A.obj.of_mem_gradedSectionsGrading d s⟩ :=
        Subtype.ext ((DirectSum.lof Γ(Y, W.1) ℕ (fun n => Γ(A.obj.X n, W.1)) d).map_smul c s)
      let : Module Γ(Y, W.1) Γ(TauCeti.tensorPow chamber.lineBundle.obj d,
          (p.left : X ⟶ Y) ⁻¹ᵁ W.1) :=
        Module.compHom _ ((p.left : X ⟶ Y).app W.1).hom
      change chamber.sectionMap r hr W d _ = _
      rw [h]
      exact (chamber.sectionMap r hr W d).map_smul c _)
  exact ⟨e, he⟩

/-- Restriction of homogeneous sections to the embedded scheme, followed by an isomorphism of the
restricted twisting sheaf with a sheaf `G`, is a morphism of sheaves on the base. -/
theorem exists_restrictedProjCoordinateSection_hom {X Y : Scheme}
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) (p : X ⟶ Y) (hi : i ≫ A.relativeProjToBase = p) (d : ℕ)
    (G : X.Modules)
    (tw : (Scheme.Modules.pullback i).obj (A.relativeProjTwistingSheaf (d : ℤ)) ≅ G) :
    ∃ res : A.X d ⟶ (Scheme.Modules.pushforward p).obj G,
      ∀ (W : Y.Opens) (a : Γ(A.X d, W)),
        res.app W a = tw.hom.app (p ⁻¹ᵁ W) (restrictedProjCoordinateSection A i p hi W d a) := by
  refine ⟨A.relativeProjToTwistingSheaf (j := d) (n := (d : ℤ)) rfl ≫
    (Scheme.Modules.pushforward A.relativeProjToBase).map
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (A.relativeProjTwistingSheaf (d : ℤ))) ≫
    (Scheme.Modules.pushforwardComp i A.relativeProjToBase).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr hi).hom.app _ ≫
    (Scheme.Modules.pushforward p).map tw.hom, fun W a => ?_⟩
  rw [restrictedProjCoordinateSection_def]
  subst hi
  refine Eq.trans ?_ (congrArg (tw.hom.app ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W))
    ((Scheme.Hom.pullbackSectionsLE_apply i _ _ _ _ _).trans
      (congrArg _ (Scheme.Hom.pullbackSections_apply i _ _ _)))).symm
  rfl

end HodgeAtoms
