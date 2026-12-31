module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Refinement

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits

universe w

/-- Transfer local bases and finite presentations separately along a family of functors
on slices. In particular no common refinement by pullbacks on the second site is needed. -/
@[blueprint "finite_locally_free_of_slice_functors"]
theorem finiteLocallyFree_of_sliceFunctors
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y, HasSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    (M : SheafOfModules.{w} R) (N : SheafOfModules.{w} S)
    (h : ∀ (L : Type w) (Y : L → D), K.CoversTop Y →
      ∃ (I : Type w) (U : I → C) (_ : J.CoversTop U) (j : I → L)
        (T : ∀ i, SheafOfModules.{w} (S.over (Y (j i))) ⥤ SheafOfModules.{w} (R.over (U i)))
        (_ : ∀ i, PreservesColimitsOfSize.{w, w} (T i))
        (_ : ∀ i, SheafOfModules.unit (R.over (U i)) ≅
          (T i).obj (SheafOfModules.unit (S.over (Y (j i))))),
        Nonempty (∀ i, (T i).obj (N.over (Y (j i))) ≅ M.over (U i)))
    (hN : SheafOfModules.isFiniteLocallyFree S N) :
    SheafOfModules.isFiniteLocallyFree R M := by
  obtain ⟨hfree, hfp⟩ := hN
  constructor
  · let _ : N.IsLocallyFree := hfree
    obtain ⟨q, hq⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M := N)
    obtain ⟨I, U, hU, j, T, hT, η, ⟨e⟩⟩ := h q.I q.X q.coversTop
    refine ⟨⟨{
      I := I
      X := U
      coversTop := hU
      generators := fun i => (q.generators (j i)).mapIso (T i) (η i) (e i)
    }, ⟨?_⟩⟩⟩
    intro i
    exact SheafOfModules.GeneratingSections.isIso_mapIso_π
      (q.generators (j i)) (T i) (η i) (e i)
  · let _ : N.IsFinitePresentation := hfp
    obtain ⟨p, hp⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData N
    obtain ⟨I, U, hU, j, T, hT, η, ⟨e⟩⟩ := h p.I p.X p.coversTop
    refine ⟨⟨{
      I := I
      X := U
      coversTop := hU
      presentation := fun i =>
        ((p.presentation (j i)).map (T i) (η i)).ofIsIso (e i).hom
    }, ⟨?_⟩⟩⟩
    intro i
    exact inferInstanceAs
      (((p.presentation (j i)).map (T i) (η i)).ofIsIso (e i).hom).IsFinite

end HodgeAtoms.Stack
