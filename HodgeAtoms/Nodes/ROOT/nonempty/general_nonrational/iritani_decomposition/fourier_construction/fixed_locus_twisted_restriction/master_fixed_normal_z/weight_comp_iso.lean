module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_exact_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false
local notation "pback" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
theorem equivariantConormalWeight_comp_iso {Base : Scheme.{0}}
    {G : Over Base} [GrpObj G] [Flat G.hom]
    {Z D D' : Over Base} [ModObj G D] [ModObj G D']
    (s : Z ⟶ D) (e : D ≅ D') [IsModHom G e.hom] [IsClosedImmersion s.left] :
    letI : ModObj G Z := ModObj.trivialAction G Z
    ∀ [IsModHom G s],
    letI : IsClosedImmersion (s ≫ e.hom).left := IsClosedImmersion.comp s.left e.hom.left
    let q := (snd G Z).left
    ∀ {C : Z.left.Modules} (ψ : C ⟶ (s ≫ e.hom).left.conormal.obj) (w : Γ((G ⊗ Z).left, ⊤)),
      (pback q).map ψ ≫ (equivariantConormalPullbackIso (G := G) (s ≫ e.hom)).hom =
        globalSectionsSmul ((pback q).obj C) w ≫ (pback q).map ψ →
      ∃ β : (s ≫ e.hom).left.conormal.obj ≅ s.left.conormal.obj,
        (pback q).map (ψ ≫ β.hom) ≫ (equivariantConormalPullbackIso (G := G) s).hom =
          globalSectionsSmul ((pback q).obj C) w ≫ (pback q).map (ψ ≫ β.hom) := by
  let : ModObj G Z := ModObj.trivialAction G Z
  have : IsClosedImmersion (s ≫ e.hom).left := IsClosedImmersion.comp s.left e.hom.left
  intro hs q C ψ w hw
  let t := s ≫ e.hom
  have h : s.left ≫ e.hom.left = 𝟙 Z.left ≫ t.left := (Category.id_comp t.left).symm
  have sq : IsPullback s.left (𝟙 Z.left) e.hom.left t.left :=
    IsPullback.of_vert_isIso ⟨h⟩
  have : IsIso (Stack.conormalSquareMap h) := conormalSquareFlatIso sq
  let β : t.left.conormal.obj ≅ s.left.conormal.obj :=
    ((Scheme.Modules.pullbackId Z.left).app t.left.conormal.obj).symm ≪≫
      asIso (Stack.conormalSquareMap h)
  refine ⟨β, ?_⟩
  let a := equivariantConormalPullbackIso (G := G) t
  let b := equivariantConormalPullbackIso (G := G) s
  have hi : a.inv ≫ (pback q).map β.hom = (pback q).map β.hom ≫ b.inv :=
    equivariantConormalPullbackIso_comp_rightMap (G := G) s e.hom
  have he : (pback q).map β.hom ≫ b.hom = a.hom ≫ (pback q).map β.hom := by
    rw [← cancel_epi a.inv, Iso.inv_hom_id_assoc, ← Category.assoc, hi,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (pback q).map ψ ≫ a.hom = _ at hw
  change (pback q).map (ψ ≫ β.hom) ≫ b.hom = _
  rw [Functor.map_comp, Category.assoc, he, reassoc_of% hw]

end HodgeAtoms
